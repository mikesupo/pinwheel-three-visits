import Middle
import Reflect
import PinnedResult
/- S.A.I.L. • Michael S. Moniz • Astra • 30 December 2026.
   Claim A on actual words. Sorting argument adapted from Claude's
   pivot_split. The distinguished task is the given P throughout. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int} {P : T}

theorem placeP (feas : Feasible w s f) (hP : P ∈ s) :
    ∃ X Y, (s.erase P).Perm (X ++ Y) ∧ X.length = prefixSize w s P ∧
      X.Pairwise (fun x y => visit w 1 x < visit w 1 y) ∧
      Y.Pairwise (fun x y => visit w 1 x < visit w 1 y) ∧
      (∀ i ∈ X, visit w 1 i - (s.length : Int) ≤ (X.length : Int)) ∧
      (∀ i ∈ Y, (X.length : Int)+2 ≤ visit w 1 i - (s.length : Int)) ∧
      s.length = X.length + 1 + Y.length := by
  have times := times_of feas
  have p0 := List.perm_cons_erase hP
  have u1 : Unique (s.erase P) (visit w 1) := sub_unique List.erase_sublist times.2.1
  obtain ⟨t, pt, inc⟩ := ascending u1
  let r := rankOf (s.erase P) (visit w 1)
  have rk : ByRank t r := by
    intro i hi
    simp only [r, rankOf]
    rw [← pt.countP_eq, countBelow inc i hi]; omega
  have mono := orderedDiff (b := visit w 1) (r := r) inc rk
  obtain ⟨X, Y, e, hX, hY⟩ := cut (u := fun x => visit w 1 x - r x) mono ((s.length : Int) + 1)
  have size : prefixSize w s P = X.length := by
    unfold prefixSize
    rw [← pt.countP_eq, e, List.countP_append]
    have x1 : X.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = X.length :=
      List.countP_eq_length.mpr (fun i hi => by have := hX i hi; simp; omega)
    have y0 : Y.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = 0 :=
      List.countP_eq_zero.mpr (fun i hi => by have := hY i hi; simp; omega)
    show X.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) +
      Y.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = X.length
    omega
  have parts := rankParts (L := X) (M := []) (R := Y) (r := r) (by rw [List.nil_append, ← e]; exact rk)
  have rX : ∀ i ∈ X, r i ≤ (X.length : Int) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have := parts.1 k hk
    omega
  have rY : ∀ i ∈ Y, (X.length : Int) < r i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have := parts.2.2 k hk
    simp only [List.length_nil] at this
    omega
  have per : (s.erase P).Perm (X ++ Y) := by rw [← e]; exact pt.symm
  rw [e] at inc
  obtain ⟨ix,iy,_⟩ := List.pairwise_append.mp inc
  refine ⟨X,Y,per,size.symm,ix,iy,?_,?_,?_⟩
  · intro i hi
    have := hX i hi
    have := rX i hi
    omega
  · intro i hi
    have := hY i hi
    have := rY i hi
    omega
  · have a := p0.length_eq
    have b := per.length_eq
    rw [List.length_cons] at a
    rw [List.length_append] at b
    omega

theorem stayAtP (feas : Feasible w s f) (hP : P ∈ s)
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7)
    (safeL : visit w 1 P - (s.length : Int) < (prefixSize w s P : Int)+1 →
       (prefixSize w s P : Int)+1+(f P-s.length) ≤ 2)
    (safeR : (prefixSize w s P : Int)+1 < visit w 1 P - (s.length : Int) →
       ((s.length : Int)-prefixSize w s P)+(f P-s.length) ≤ 2) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  obtain ⟨L,R,per,len,il,ir,tl,tr,e⟩ := placeP feas hP
  have p := (List.perm_cons_erase hP).trans (List.perm_cons_append_cons P per)
  let n : Int := s.length
  let b := fun i => visit w 1 i - n
  let d := fun i => f i - n
  have t := times_of feas
  have z : Data s (visit w 0) b (fun i => visit w 2 i - 2*n) d := by
    refine ⟨t.1,transformed (g:=fun v => v-n) t.2.1 ?_,
      transformed (g:=fun v => v-2*n) t.2.2.1 ?_,?_⟩
    · intro i _ j _ he; dsimp at he; omega
    · intro i _ j _ he; dsimp at he; omega
    intro i hi
    have := t.2.2.2 i hi
    unfold b d n; omega
  have sum : -total d L - total d R ≤ 7 := by
    change -total d (s.erase P) ≤ 7 at budget
    rw [total_perm d per,total_append] at budget; omega
  obtain ⟨x,y,u,hx,hy,hu,hg⟩ := stayRounds (data_perm z p)
    (il.imp (fun hh => by unfold b; omega)) (ir.imp (fun hh => by unfold b; omega))
    tl tr sum (by unfold b d n; omega) (by unfold b d n; omega)
  refine word_of feas.1 ⟨x,y,u,row_perm p.symm hx,row_perm p.symm hy,row_perm p.symm hu,?_⟩
  intro i hi
  have := hg i (p.mem_iff.mp hi)
  unfold d n at this; omega

/-- Deletion slack at most seven for the supplied pivot gives three rounds.
    No rank bound, pivot minimality, finite task cap or supplied table premise. -/
theorem claimA7 (feas : Feasible w s f) (hP : P ∈ s)
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  by_cases h : (visit w 1 P - (s.length : Int) < (prefixSize w s P : Int)+1 ∧
        2 < (prefixSize w s P : Int)+1+(f P-s.length)) ∨
       ((prefixSize w s P : Int)+1 < visit w 1 P - (s.length : Int) ∧
        2 < ((s.length : Int)-prefixSize w s P)+(f P-s.length))
  · exact eitherTakenIf pinnedVerified feas hP budget h
  · exact stayAtP feas hP budget (by omega) (by omega)

/-- Direct occurrence-count formulation, with slack written as a sum of n-f. -/
theorem claimA_note (h : NoteWord w s f) (hp : P ∈ s)
    (le : total (fun i => (s.length : Int) - f i) (s.erase P) ≤ 7) :
    ∃ w', NoteWord w' s f ∧ ThreeRounds s w' := by
  have budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7 := by
    rw [total_sub (fun _ => (s.length : Int)) f] at le
    rw [total_sub f (fun _ => (s.length : Int))]
    omega
  obtain ⟨w',hw,hr⟩ := claimA7 (note_iff.mp h) hp budget
  exact ⟨w',note_iff.mpr hw,hr⟩

theorem necessaryBoth (feas : Feasible w s f)
    (no : ¬ ∃ w', Feasible w' s f ∧ ThreeRounds s w') :
    9 ≤ s.length ∧ ¬ Window w s 7 ∧
    ∀ p ∈ s, 8 ≤ -total (fun i => f i - (s.length : Int)) (s.erase p) := by
  obtain ⟨n,win⟩ := necessary_any feas no
  refine ⟨n,win,?_⟩
  intro p hp
  exact Classical.byContradiction (fun h => no (claimA7 feas hp (by omega)))

#check claimA7
#check claimA_note
#check necessaryBoth
#print axioms stayAtP
#print axioms claimA7
#print axioms claimA_note
#print axioms necessaryBoth
end Three
