import Three
/- Claude, Return 002, 30 December 2026. The first joining lemma: a local certificate on a
   group G gives a whole outer row. Lean 4.19.0, on Astra's Three.lean definitions. -/
namespace Three
variable {T : Type} {s G : List T} {c v U : T → Int}

/-- Distinct values at most n = |s|: at least j of them are at most j. -/
theorem count_low (hd : Desc s c) (hi : ∀ i ∈ s, c i ≤ (s.length : Int)) :
    ∀ j : Nat, j ≤ s.length → j ≤ s.countP (fun i => decide (c i ≤ (j : Int))) := by
  induction s with
  | nil => intro j hj; simpa using hj
  | cons x xs ih =>
    intro j hj
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
    have htail : ∀ i ∈ xs, c i ≤ (xs.length : Int) := by
      intro i h
      have h1 := hx i h
      have h2 := hi x (by simp)
      rw [List.length_cons] at h2
      omega
    by_cases hj' : j ≤ xs.length
    · have := ih ht htail j hj'
      rw [List.countP_cons]; omega
    · have hj'' : j = (x :: xs).length := by
        rw [List.length_cons] at hj ⊢; omega
      have all : (x :: xs).countP (fun i => decide (c i ≤ (j : Int))) = (x :: xs).length := by
        rw [List.countP_eq_length]
        intro i h
        have := hi i h
        simp; omega
      omega

/-- Counting condition gives an assignment (tasks listed by non-increasing release). -/
theorem hall_sorted (hd : s.Pairwise (fun i j => v i ≥ v j)) (hn : s.Nodup)
    (count : ∀ j : Nat, j ≤ s.length → j ≤ s.countP (fun i => decide (v i ≤ (j : Int)))) :
    ∃ z, Row s z ∧ ∀ i ∈ s, v i ≤ z i := by
  classical
  induction s with
  | nil => exact ⟨v, by simp [Row, Unique], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨hnx, hnt⟩ := List.nodup_cons.mp hn
    have top : v x ≤ (xs.length : Int) + 1 := by
      have h := count (xs.length + 1) (by simp)
      have full : (x :: xs).countP (fun i => decide (v i ≤ ((xs.length + 1 : Nat) : Int)))
          = (x :: xs).length := by
        have := List.countP_le_length (p := fun i => decide (v i ≤ ((xs.length + 1 : Nat) : Int)))
          (l := x :: xs)
        rw [List.length_cons] at this ⊢; omega
      have := (List.countP_eq_length.mp full) x (by simp)
      simpa using this
    have tail : ∀ j : Nat, j ≤ xs.length →
        j ≤ xs.countP (fun i => decide (v i ≤ (j : Int))) := by
      intro j hj
      by_cases hv : v x ≤ (j : Int)
      · have all : xs.countP (fun i => decide (v i ≤ (j : Int))) = xs.length := by
          rw [List.countP_eq_length]
          intro i h
          have := hx i h
          simp; omega
        omega
      · have h := count j (by rw [List.length_cons]; omega)
        rw [List.countP_cons] at h
        simpa [hv] using h
    obtain ⟨z, ⟨hu, hz⟩, hc⟩ := ih ht hnt tail
    let f := fun i => if i = x then (xs.length : Int) + 1 else z i
    have he : ∀ i ∈ xs, f i = z i := by
      intro i h
      have : i ≠ x := fun e => hnx (e ▸ h)
      simp [f, this]
    have hf : f x = (xs.length : Int) + 1 := by simp [f]
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · unfold Unique
      rw [List.map_cons, List.nodup_cons, List.map_congr_left he]
      refine ⟨?_, hu⟩
      intro h
      obtain ⟨i, hit, hi⟩ := List.mem_map.mp h
      have := hz i hit; omega
    · intro i h
      rw [List.length_cons]
      rcases List.mem_cons.mp h with rfl | hit
      · omega
      · have := hz i hit; rw [he i hit]; omega
    · intro i h
      rcases List.mem_cons.mp h with rfl | hit
      · omega
      · rw [he i hit]; exact hc i hit

/-- Counting condition gives an assignment, any order. -/
theorem hall (hn : s.Nodup)
    (count : ∀ j : Nat, j ≤ s.length → j ≤ s.countP (fun i => decide (v i ≤ (j : Int)))) :
    ∃ z, Row s z ∧ ∀ i ∈ s, v i ≤ z i := by
  let le := fun i j => decide (v i ≥ v j)
  have h := List.sorted_mergeSort (le := le)
    (by simp [le]; intros; omega) (by simp [le]; intros; omega) s
  have hp := List.mergeSort_perm s le
  have hs : (s.mergeSort le).Pairwise (fun i j => v i ≥ v j) :=
    h.imp (by intro i j hij; simpa [le] using hij)
  obtain ⟨z, ⟨hu, hz⟩, hc⟩ := hall_sorted hs (hp.nodup_iff.mpr hn) (by
    intro j hj
    rw [hp.countP_eq]
    exact count j (by rw [← hp.length_eq]; exact hj))
  refine ⟨z, ⟨(hp.map z).nodup_iff.mp hu, fun i hi => ?_⟩, fun i hi => hc i (hp.mem_iff.mpr hi)⟩
  rw [← hp.length_eq]
  exact hz i (hp.mem_iff.mpr hi)

/-- Transfer (Section 2 of the Seven Units note). `G` is the repaired group, `U` its local upper
    bounds, `v` the true releases, `c` the original third columns and `t` the threshold. -/
theorem transfer {t : Int} (hsub : G.Sublist s) (hc : Unique s c)
    (hcn : ∀ i ∈ s, c i ≤ (s.length : Int))
    (bound : ∀ i ∈ G, v i ≤ U i)
    (cert : ∀ j : Nat, 1 ≤ j → (j : Int) < t → j ≤ G.countP (fun i => decide (U i ≤ (j : Int))))
    (rest : ∀ i ∈ s, v i ≤ c i ∨ v i ≤ t) :
    ∃ z, Row s z ∧ ∀ i ∈ s, v i ≤ z i := by
  have hn : s.Nodup := by
    unfold Unique at hc
    unfold List.Nodup at hc ⊢
    rw [List.pairwise_map] at hc
    exact hc.imp (fun h e => h (congrArg c e))
  apply hall hn
  intro j hj
  by_cases h0 : j = 0
  · omega
  by_cases hjt : (j : Int) < t
  · have h1 := cert j (by omega) hjt
    have h2 : G.countP (fun i => decide (U i ≤ (j : Int)))
        ≤ G.countP (fun i => decide (v i ≤ (j : Int))) := by
      apply List.countP_mono_left
      intro i hi h
      have := bound i hi
      simp at h ⊢; omega
    have h3 := hsub.countP_le (p := fun i => decide (v i ≤ (j : Int)))
    omega
  · obtain ⟨q, hp, hd⟩ := ordered hc
    have h1 := count_low hd (fun i hi => by
      rw [← hp.length_eq]; exact hcn i (hp.mem_iff.mpr hi)) j (by rw [← hp.length_eq]; exact hj)
    have h2 : q.countP (fun i => decide (c i ≤ (j : Int)))
        ≤ q.countP (fun i => decide (v i ≤ (j : Int))) := by
      apply List.countP_mono_left
      intro i hi h
      have := rest i (hp.mem_iff.mpr hi)
      simp at h ⊢; omega
    rw [hp.countP_eq (fun i => decide (v i ≤ (j : Int)))]
    omega

/-- Clipping never loosens a release: the local bound stays above the true one. -/
theorem clip_bound (a b d A B y : Int) (gap : a + d ≤ b) (hA : A ≤ a) (hB : b ≤ B) :
    y + d ≤ y + B - A := by omega

#print axioms transfer
#print axioms hall
#print axioms clip_bound
end Three

namespace Three
/- Control: the certificate must reach j = t - 1. With the range cut to j + 1 < t the conclusion
   fails for one task with c = 1, U = v = 2, t = 2. -/
theorem cert_range_needed :
    (∀ j : Nat, 1 ≤ j → (j : Int) + 1 < 2 → j ≤ [()].countP (fun _ => decide ((2 : Int) ≤ (j : Int))))
    ∧ (∀ i ∈ [()], (fun _ : Unit => (2 : Int)) i ≤ (fun _ : Unit => (1 : Int)) i
        ∨ (fun _ : Unit => (2 : Int)) i ≤ 2)
    ∧ ¬ ∃ z : Unit → Int, Row [()] z ∧ ∀ i ∈ [()], (2 : Int) ≤ z i := by
  refine ⟨fun j h1 h2 => by omega, fun _ _ => Or.inr (Int.le_refl _), ?_⟩
  intro ⟨z, ⟨_, hz⟩, h⟩
  have h1 := (hz () (by simp)).2
  have h2 := h () (by simp)
  simp at h1
  omega
#print axioms cert_range_needed
end Three
