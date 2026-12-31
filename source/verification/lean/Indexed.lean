import Rank
/- Direct zero-based counts on a list sorted by second visits. -/
namespace Three
variable {T : Type} {s : List T} {x v w f : T → Int}

def deviation (s : List T) (v : T → Int) (i : Nat) :=
  at_ (s.map v) i - (s.length : Int) - ((i : Int)+1)

def IndexWindow (s : List T) (v : T → Int) (k : Nat) :=
  s.Pairwise (fun a b => v a < v b) ∧
  (List.range s.length).countP (fun i => decide (deviation s v i < 0)) ≤ k ∧
  (List.range s.length).countP (fun i => decide (0 < deviation s v i)) ≤ k

theorem byIndex {k : Nat} (facts : Through k) (h : Times s x v w f)
    (test : IndexWindow s v k) : Scheduled s f := by
  have nd : s.Nodup := test.1.imp (fun lt e => by subst_vars; omega)
  obtain ⟨r,hr⟩ := realize nd (cast (orders s.length)) (by simp [cast,orders])
  have rk : ByRank s r := by
    intro i hi
    rw [← atMap r hi, hr]
    simp [cast,orders,at_,List.getD_eq_getElem?_getD,hi]
  let u := fun a => v a - (s.length : Int) - r a
  have he : s.map u = (List.range s.length).map (deviation s v) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have h' : i < s.length := by simpa using hi
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    simp only [u,deviation,atMap v h',rk i h']
  have counts (p : Int → Bool) :
      s.countP (fun a => p (u a)) = (List.range s.length).countP
        (fun i => p (deviation s v i)) := by
    simpa only [List.countP_map, Function.comp_def] using congrArg (List.countP p) he
  apply rankSchedule facts h (r:=r)
  refine ⟨test.1,rk,?_,?_⟩
  · apply Nat.le_trans _ test.2.1
    rw [← counts (fun d => decide (d < 0))]
    apply List.countP_mono_left
    intro a _ ha
    simp [u] at ha ⊢; omega
  · apply Nat.le_trans _ test.2.2
    rw [← counts (fun d => decide (0 < d))]
    apply List.countP_mono_left
    intro a _ ha
    simp [u] at ha ⊢; omega

#print axioms byIndex
end Three
