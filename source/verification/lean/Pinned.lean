import Cover
/- S.A.I.L. • Michael S. Moniz • Astra • Seven Units §4.2.
   A pinned order has A_k = k+4 at some one-based position k in 1..4.
   This checks the restricted case only, using Claude's leaf_sound. -/
namespace Three
def fixedB : List Int := [0,1,2,3,4,5,6,7]
def pinned (a : List Nat) : Bool :=
  a.getD 0 0 == 5 || a.getD 1 0 == 6 || a.getD 2 0 == 7 || a.getD 3 0 == 8

def PinnedFact : Prop :=
  ∀ a : List Nat, a.Perm (orders 8) → pinned a = true → Passes 8 fixedB (cast a)

def pinnedCheck : List (List Nat) → List (Int × List Int) → Bool
  | [], [] => true
  | a :: l, (t,y) :: rest => leafOK 8 0 (cast a) fixedB y t && pinnedCheck l rest
  | _, _ => false

theorem pinnedSound : ∀ (l : List (List Nat)) (z : List (Int × List Int)),
    pinnedCheck l z = true → ∀ a ∈ l, Passes 8 fixedB (cast a) := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro z h a ha
    cases z with
    | nil => simp [pinnedCheck] at h
    | cons p ps =>
      rw [pinnedCheck,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact leaf_sound h.1 (fun _ _ => Int.le_refl _) (fun _ _ _ => rfl)
      · exact ih ps h.2 a ha

def tails8 := perms [2,3,4,5,6,7,8]
def pinList (l : List (List Nat)) := (l.flatMap (inserts 1)).filter pinned
def pSlice (lo hi : Nat) := pinList ((tails8.drop lo).take (hi-lo))
def PinRange (lo hi : Nat) : Prop := ∀ a ∈ pSlice lo hi, Passes 8 fixedB (cast a)

theorem proveSlice {lo hi : Nat} {z : List (Int × List Int)}
    (h : pinnedCheck (pSlice lo hi) z = true) : PinRange lo hi := pinnedSound _ _ h

theorem PinRange.join {lo mid hi : Nat} (x : PinRange lo mid) (y : PinRange mid hi)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) : PinRange lo hi := by
  intro a ha
  have e : pSlice lo hi = pSlice lo mid ++ pSlice mid hi := by
    unfold pSlice pinList
    rw [show hi-lo = (mid-lo)+(hi-mid) by omega,List.take_add,List.drop_drop,
      show lo+(mid-lo) = mid by omega,List.flatMap_append,List.filter_append]
  rw [e] at ha
  rcases List.mem_append.mp ha with u|u
  · exact x a u
  · exact y a u

theorem PinRange.finish {n : Nat} (h : PinRange 0 n) (len : tails8.length = n) :
    PinnedFact := by
  intro a ha pin
  apply h
  unfold pSlice
  rw [List.drop_zero,Nat.sub_zero,← len,List.take_length]
  apply List.mem_filter.mpr
  refine ⟨?_,pin⟩
  have hmem := mem_perms _ a ha
  change a ∈ perms [1,2,3,4,5,6,7,8] at hmem
  rw [perms] at hmem
  exact hmem
#print axioms pinnedSound
#print axioms PinRange.join
#print axioms PinRange.finish
end Three
