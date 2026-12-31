import Word
/- S.A.I.L. • Michael S. Moniz • Astra • 30 Dec 2026
   In a nonempty feasible word, neither strict rank deviation can occur for
   every task. First and second visits alone would need 2n distinct slots
   in a segment of length 2n−1. The other direction uses visits two and three. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}

theorem slotOwner (h : Feasible w s f) {i : T} (hi : i ∈ s) {k : Nat} (hk : k < 3) :
    w[(spots w i).getD k 0]? = some i := by
  obtain ⟨p,q,r,e,_⟩ := h.2.2 i hi
  apply (mem_spots (w:=w) (i:=i) (k:=(spots w i).getD k 0) ?_).2
  rw [e]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> simp

theorem pairSlots (h : Feasible w s f) {k j : Nat} (hk : k < 3) (hj : j < 3)
    (uk : Unique s (visit w k)) (uj : Unique s (visit w j))
    (sep : ∀ i ∈ s, visit w k i < visit w j i) :
    (s.map (visit w k) ++ s.map (visit w j)).Nodup := by
  refine List.pairwise_append.mpr ⟨uk,uj,?_⟩
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  intro he
  have e : (spots w x).getD k 0 = (spots w y).getD j 0 := by
    unfold visit at he; omega
  have hh := slotOwner h hx hk
  rw [e,slotOwner h hy hj] at hh
  have : y = x := Option.some.inj hh
  subst y
  have := sep x hx
  omega

theorem slotBound {L : List Int} (nd : L.Nodup) (start : Int) (pos : 0 < L.length)
    (bd : ∀ x ∈ L, start < x ∧ x < start + (L.length : Int)) : False := by
  have hu : Unique L id := by simpa [Unique] using nd
  have ht := transformed (g := fun x => x - start) hu
    (fun _ _ _ _ he => by simp at he; exact he)
  have := low ht (fun i hi => by have := bd i hi; simp only [id]; omega)
  have := high ht (fun i hi => by have := bd i hi; simp only [id]; omega)
  omega

theorem atMostPred (h : Feasible w s f) (pos : ∀ i ∈ s, 1 ≤ f i) :
    Window w s (s.length - 1) := by
  have ht := times_of h
  let v := visit w 1
  have hr : ∀ i ∈ s, 1 ≤ rankOf s v i ∧ rankOf s v i ≤ (s.length : Int) := by
    intro i hi
    have hp : 0 < s.countP (fun j => decide (v j ≤ v i)) :=
      List.countP_pos_iff.mpr ⟨i,hi,by simp⟩
    have hu := List.countP_le_length (l:=s) (p:=fun j => decide (v j ≤ v i))
    unfold rankOf; omega
  have limit (p : T → Bool) (impossible : 0 < s.length → (∀ i ∈ s, p i = true) → False) :
      s.countP p ≤ s.length - 1 := by
    have := List.countP_le_length (l:=s) (p:=p)
    by_cases he : s.countP p = s.length
    · by_cases hp : 0 < s.length
      · exact False.elim (impossible hp (List.countP_eq_length.mp he))
      · omega
    · omega
  constructor
  · apply limit
    intro hn allLow
    have nd := pairSlots h (k:=0) (j:=1) (by omega) (by omega) ht.1 ht.2.1
      (fun i hi => by have := pos i hi; have := ht.2.2.2 i hi; omega)
    apply slotBound nd 0 (by simp; omega)
    intro x hx
    simp only [List.length_append, List.length_map]
    have bound (i : T) (hi : i ∈ s) : 0 < visit w 0 i ∧ visit w 0 i < visit w 1 i ∧
        visit w 1 i < 2*(s.length : Int) := by
      have := decide_eq_true_eq.mp (allLow i hi)
      have := hr i hi
      have := pos i hi
      have := ht.2.2.2 i hi
      unfold v at *
      omega
    rcases List.mem_append.mp hx with hx|hx <;>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx <;> have := bound i hi <;> omega
  · apply limit
    intro hn allHigh
    have nd := pairSlots h (k:=1) (j:=2) (by omega) (by omega) ht.2.1 ht.2.2.1
      (fun i hi => by have := pos i hi; have := ht.2.2.2 i hi; omega)
    apply slotBound nd ((s.length : Int)+1) (by simp; omega)
    intro x hx
    simp only [List.length_append, List.length_map]
    have bound (i : T) (hi : i ∈ s) : (s.length : Int)+1 < visit w 1 i ∧
        visit w 1 i < visit w 2 i ∧ visit w 2 i ≤ 3*(s.length : Int) := by
      have := decide_eq_true_eq.mp (allHigh i hi)
      have := hr i hi
      have := pos i hi
      have := ht.2.2.2 i hi
      unfold v at *
      omega
    rcases List.mem_append.mp hx with hx|hx <;>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx <;> have := bound i hi <;> omega

#print axioms pairSlots
#print axioms slotBound
#print axioms atMostPred
end Three
