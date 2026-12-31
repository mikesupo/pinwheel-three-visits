import SixRanks
/- Claude, Return 004. Certify a table block by block: each block proves the local fact for a slice
   of the order list, and the slices are chained. No list of all orders is stored or compared. -/
namespace Three

/-- One tree for each order of the slice, neither list longer than the other. -/
def rows (q : Nat) : List (List Nat) → List Tree → Bool
  | [], [] => true
  | a :: as, t :: ts => check q (cast a) q [] t && rows q as ts
  | _, _ => false

def slice (q lo hi : Nat) : List (List Nat) := ((perms (orders q)).drop lo).take (hi - lo)

/-- The local fact for the orders numbered lo to hi-1 in the list `perms (orders q)`. -/
def Covered (q lo hi : Nat) : Prop := ∀ a ∈ slice q lo hi, ∀ B, Adm q B → Passes q B (cast a)

theorem rows_sound {q : Nat} : ∀ (as : List (List Nat)) (ts : List Tree), rows q as ts = true →
    ∀ a ∈ as, ∀ B, Adm q B → Passes q B (cast a) := by
  intro as
  induction as with
  | nil => simp
  | cons x xs ih =>
    intro ts h a ha B hB
    cases ts with
    | nil => simp [rows] at h
    | cons t ts =>
      rw [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact check_sound q (cast a) t q [] (Nat.le_refl _) h.1 B hB
          (by rw [List.drop_eq_nil_of_le (by rw [hB.len]; omega)])
      · exact ih ts h.2 a ha B hB

theorem covered_block {q lo hi : Nat} {trees : List Tree} (h : rows q (slice q lo hi) trees = true) :
    Covered q lo hi := rows_sound _ _ h

theorem Covered.join {q lo mid hi : Nat} (x : Covered q lo mid) (y : Covered q mid hi)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) : Covered q lo hi := by
  intro a ha
  have e : slice q lo hi = slice q lo mid ++ slice q mid hi := by
    unfold slice
    rw [show hi - lo = (mid - lo) + (hi - mid) by omega, List.take_add, List.drop_drop,
      show lo + (mid - lo) = mid by omega]
  rw [e] at ha
  rcases List.mem_append.mp ha with h | h
  · exact x a h
  · exact y a h

theorem Covered.all {q n : Nat} (h : Covered q 0 n) (len : (perms (orders q)).length = n) :
    LocalFact q := by
  intro u hu B hB
  refine h u ?_ B hB
  unfold slice
  rw [List.drop_zero, Nat.sub_zero, ← len, List.take_length]
  exact mem_perms _ u hu

#print axioms covered_block
#print axioms Covered.join
#print axioms Covered.all
end Three
