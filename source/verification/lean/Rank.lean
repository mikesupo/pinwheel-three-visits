import Repair
/- S.A.I.L. • Michael S. Moniz • Astra • 30 December 2026 • Seven Units §3 -/
namespace Three
variable {T : Type} {s L M R : List T} {a b c d r : T → Int}

def ByRank (s : List T) (r : T → Int) : Prop :=
  ∀ i (h : i < s.length), r s[i] = (i : Int)+1

theorem orderedDiff (inc : s.Pairwise (fun x y => b x < b y)) (rk : ByRank s r) :
    s.Pairwise (fun x y => b x - r x ≤ b y - r y) := by
  have step : ∀ j (hj : j < s.length), ∀ i (hi : i < s.length), i ≤ j →
      b s[i] - r s[i] ≤ b s[j] - r s[j] := by
    intro j
    induction j with
    | zero =>
      intro hj i hi h
      have : i = 0 := by omega
      subst i; omega
    | succ j ih =>
      intro hj i hi h
      by_cases e : i = j+1
      · subst i; omega
      have h' : j < s.length := by omega
      have := ih h' i hi (by omega)
      have := List.pairwise_iff_getElem.mp inc j (j+1) h' hj (by omega)
      have := rk j h'
      have := rk (j+1) hj
      omega
  exact List.pairwise_iff_getElem.mpr (fun i j hi hj h => step j hj i hi (by omega))

theorem cut {u : T → Int} (p : s.Pairwise (fun x y => u x ≤ u y)) (k : Int) :
    ∃ X Y, s = X ++ Y ∧ (∀ x ∈ X, u x < k) ∧ (∀ x ∈ Y, k ≤ u x) := by
  induction s with
  | nil => exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp p
    by_cases hx : u x < k
    · obtain ⟨X,Y,e,hX,hY⟩ := ih hs
      exact ⟨x::X,Y,by rw [e,List.cons_append],by simpa [hx] using hX,hY⟩
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · omega
      · have := h y ht; omega

theorem splitEnds (inc : s.Pairwise (fun x y => b x < b y)) (rk : ByRank s r) :
    ∃ L M R, s = L ++ (M ++ R) ∧
      (∀ x ∈ L, b x < r x) ∧ (∀ x ∈ M, b x = r x) ∧ (∀ x ∈ R, r x < b x) := by
  have p := orderedDiff inc rk
  obtain ⟨X,Y,e,hX,hY⟩ := cut (u := fun x => b x - r x) p 0
  rw [e] at p
  obtain ⟨Z,W,f,hZ,hW⟩ := cut (u := fun x => b x - r x) (List.pairwise_append.mp p).2.1 1
  rw [f] at hY
  refine ⟨X,Z,W,by rw [e,f],?_,?_,?_⟩
  · intro x hx; have := hX x hx; omega
  · intro x hx
    have := hY x (List.mem_append_left _ hx)
    have := hZ x hx
    omega
  · intro x hx; have := hW x hx; omega

theorem rankParts (rk : ByRank (L ++ (M ++ R)) r) :
    (∀ i (h : i < L.length), r L[i] = (i : Int)+1) ∧
    (∀ i (h : i < M.length), r M[i] = (L.length : Int)+i+1) ∧
    (∀ i (h : i < R.length), r R[i] = (L.length : Int)+M.length+i+1) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he := rk i (by simp; omega)
    rw [List.getElem_append_left hi] at he
    exact he
  · intro i hi
    have he := rk (L.length+i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at he
    simp only [Nat.add_sub_cancel_left,List.getElem_append_left hi] at he
    omega
  · intro i hi
    have he := rk (L.length+(M.length+i)) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at he
    simp only [Nat.add_sub_cancel_left] at he
    rw [List.getElem_append_right (by omega)] at he
    simp only [Nat.add_sub_cancel_left] at he
    omega

theorem joinEnds (z : Data (L ++ (M ++ R)) a b c d) (rk : ByRank (L ++ (M ++ R)) r)
    (eqm : ∀ x ∈ M, b x = r x) {l u : T → Int}
    (left : Ready L a b l)
    (right : Ready R.reverse (flip (L ++ (M ++ R)).length c)
      (flip (L ++ (M ++ R)).length b) u) :
    Rounds (L ++ (M ++ R)) d := by
  classical
  let n : Int := (L ++ (M ++ R)).length
  have hn : n = (L.length : Int) + M.length + R.length := by simp [n]; omega
  let y := fun x => if x ∈ L then l x else if x ∈ R then flip n u x else b x
  have nd : (L ++ (M ++ R)).Nodup := by
    have h := z.mid
    unfold Unique List.Nodup at h
    rw [List.pairwise_map] at h
    exact h.imp (fun hne he => hne (congrArg b he))
  have sep := List.pairwise_append.mp nd
  have sep' := List.pairwise_append.mp sep.2.1
  have yl : ∀ x ∈ L, y x = l x := fun x hx => by simp [y,hx]
  have yr : ∀ x ∈ R, y x = flip n u x := by
    intro x hx
    have h : x ∉ L := fun he => sep.2.2 x he x (List.mem_append_right _ hx) rfl
    simp [y,h,hx]
  have ym : ∀ x ∈ M, y x = b x := by
    intro x hx
    have hl : x ∉ L := fun he => sep.2.2 x he x (List.mem_append_left _ hx) rfl
    have hr : x ∉ R := fun he => sep'.2.2 x hx x he rfl
    simp [y,hl,hr]
  have bl : ∀ x ∈ L, 1 ≤ y x ∧ y x ≤ (L.length : Int) ∧ b x ≤ y x := by
    intro x hx; rw [yl x hx]
    exact ⟨(left.1.2 x hx).1,(left.1.2 x hx).2,left.2.1 x hx⟩
  have br : ∀ x ∈ R, (L.length : Int)+M.length < y x ∧ y x ≤ n ∧ y x ≤ b x := by
    intro x hx
    have := right.1.2 x (List.mem_reverse.mpr hx)
    have := right.2.1 x (List.mem_reverse.mpr hx)
    rw [yr x hx]
    simp only [List.length_reverse, flip] at *
    unfold n at *
    omega
  have bm : ∀ x ∈ M, (L.length : Int) < y x ∧ y x ≤ (L.length : Int)+M.length := by
    intro x hx
    rw [ym x hx,eqm x hx]
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have := (rankParts rk).2.1 i hi
    omega
  have row : Row (L ++ (M ++ R)) y := by
    constructor
    · unfold Unique List.Nodup
      rw [List.pairwise_map,List.pairwise_append,List.pairwise_append]
      refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
      · have h := left.1.1
        unfold Unique List.Nodup at h
        rw [List.pairwise_map] at h
        exact h.imp_of_mem (fun {x z} hx hz hne => by rw [yl x hx,yl z hz]; exact hne)
      · have h := sub_unique ((List.sublist_append_left M R).trans
          (List.sublist_append_right L _)) z.mid
        unfold Unique List.Nodup at h
        rw [List.pairwise_map] at h
        exact h.imp_of_mem (fun {x z} hx hz hne => by rw [ym x hx,ym z hz]; exact hne)
      · have h := right.1.1
        unfold Unique List.Nodup at h
        rw [List.pairwise_map,List.pairwise_reverse] at h
        apply h.imp_of_mem
        intro x w hx hw hne
        rw [yr x hx,yr w hw]
        unfold flip; omega
      · intro x hx w hw; have := bm x hx; have := br w hw; omega
      · intro x hx w hw
        have := bl x hx
        rcases List.mem_append.mp hw with h | h
        · have := bm w h; omega
        · have := br w h; omega
    · intro x hx
      change 1 ≤ y x ∧ y x ≤ n
      simp only [List.mem_append] at hx
      rcases hx with h | h | h
      · have := bl x h; omega
      · have := bm x h; omega
      · have := br x h; omega
  refine assemble z row (left.2.2 _ L d y (List.sublist_append_left _ _) (.refl _) yl ?_)
    (right.2.2 _ R d (flip n y) ((List.sublist_append_right M R).trans
      (List.sublist_append_right L _)) (List.reverse_perm _) ?_ ?_)
  · intro x hx h
    simp only [List.mem_append] at hx
    rcases hx with h' | h' | h'
    · contradiction
    · rw [ym x h']; exact Int.le_refl _
    · exact (br x h').2.2
  · intro x hx
    rw [flip,yr x (List.mem_reverse.mp hx)]
    unfold flip; omega
  · intro x hx h
    simp only [List.mem_append] at hx
    change flip n y x ≤ flip n b x
    unfold flip
    rcases hx with h' | h' | h'
    · have := bl x h'; omega
    · have := ym x h'; omega
    · exact False.elim (h (List.mem_reverse.mpr h'))

def Through (k : Nat) := ∀ q : Nat, 0 < q → q ≤ k → LocalFact q

theorem sortedRounds {k : Nat} (facts : Through k)
    (z : Data s a b c d) (inc : s.Pairwise (fun x y => b x < b y))
    (rk : ByRank s r)
    (lo : s.countP (fun x => decide (b x < r x)) ≤ k)
    (hi : s.countP (fun x => decide (r x < b x)) ≤ k) :
    Rounds s d := by
  obtain ⟨X,Y,Z,e,hX,hY,hZ⟩ := splitEnds inc rk
  subst s
  let n : Int := (X ++ (Y ++ Z)).length
  have hn : n = (X.length : Int) + Y.length + Z.length := by simp [n]; omega
  have subX := List.sublist_append_left X (Y ++ Z)
  have subZ := (List.sublist_append_right Y Z).trans (List.sublist_append_right X _)
  have nd : (X ++ (Y ++ Z)).Nodup := by
    exact inc.imp (fun h e => by subst_vars; omega)
  have xlen : X.length ≤ k := by
    have he : X.countP (fun x => decide (b x < r x)) = X.length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (hX x hx))
    rw [← he]
    exact Nat.le_trans subX.countP_le lo
  have zlen : Z.reverse.length ≤ k := by
    have he : Z.countP (fun x => decide (r x < b x)) = Z.length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (hZ x hx))
    rw [List.length_reverse,← he]
    exact Nat.le_trans subZ.countP_le hi
  have lowX : ∀ i (h : i < X.length), b X[i] ≤ (i : Int) := by
    intro i h
    have := hX _ (List.getElem_mem h)
    have := (rankParts rk).1 i h
    omega
  have lowZ : ∀ i (h : i < Z.reverse.length), flip n b Z.reverse[i] ≤ (i : Int) := by
    intro i h
    have hz : Z.length - 1 - i < Z.length := by simp at h; omega
    have := hZ _ (List.getElem_mem hz)
    have := (rankParts rk).2.2 (Z.length - 1 - i) hz
    rw [List.getElem_reverse]
    simp only [List.length_reverse] at h
    unfold flip; omega
  obtain ⟨l,hl⟩ := repair (nd.sublist subX) (sub_unique subX z.fst)
    (fun x hx => (z.valid x (subX.subset hx)).1) (inc.sublist subX) lowX
    (fun h => facts _ h xlen)
  have zr := mirror z (n:=n) rfl
  have hu : Unique Z.reverse (flip n c) :=
    ((List.reverse_perm Z).map _).nodup_iff.mpr (sub_unique subZ zr.fst)
  have iz : Z.reverse.Pairwise (fun x y => flip n b x < flip n b y) := by
    apply List.pairwise_reverse.mpr
    apply (inc.sublist subZ).imp
    intro i j h
    unfold flip; omega
  obtain ⟨u,hr⟩ := repair ((List.reverse_perm Z).nodup_iff.mpr (nd.sublist subZ)) hu
    (fun x hx => (zr.valid x (subZ.subset (List.mem_reverse.mp hx))).1)
    iz lowZ (fun h => facts _ h zlen)
  exact joinEnds z rk hY hl hr

/-- Original time formulation. The input list names the tasks in increasing
    order of second visits. The ranks start at one. Outputs are row columns. -/
def RankWindow (s : List T) (v r : T → Int) (k : Nat) : Prop :=
  s.Pairwise (fun x y => v x < v y) ∧ ByRank s r ∧
  s.countP (fun x => decide (v x - (s.length : Int) < r x)) ≤ k ∧
  s.countP (fun x => decide (r x < v x - (s.length : Int))) ≤ k

def Scheduled (s : List T) (f : T → Int) : Prop :=
  ∃ u v w, Row s u ∧ Row s v ∧ Row s w ∧
    ∀ i ∈ s, u i + f i ≤ (s.length : Int) + v i ∧
      (s.length : Int) + v i + f i ≤ 2*(s.length : Int) + w i

theorem rankSchedule {x v w f : T → Int} {k : Nat} (facts : Through k)
    (h : Times s x v w f) (win : RankWindow s v r k) : Scheduled s f := by
  let n : Int := s.length
  let d := fun i => f i - n
  have data : Data s x (fun i => v i - n) (fun i => w i - 2*n) d := by
    refine ⟨h.1,transformed (g := fun t => t-n) h.2.1 ?_,
      transformed (g := fun t => t-2*n) h.2.2.1 ?_,?_⟩
    · intro i _ j _ he; dsimp at he; omega
    · intro i _ j _ he; dsimp at he; omega
    intro i hi
    have := h.2.2.2 i hi
    unfold d n; omega
  obtain ⟨u,m,z,hu,hm,hz,hg⟩ := sortedRounds facts data
    (win.1.imp (fun hlt => by omega)) win.2.1 win.2.2.1 win.2.2.2
  refine ⟨u,m,z,hu,hm,hz,?_⟩
  intro i hi
  have := hg i hi
  unfold d n at this
  omega

#print axioms splitEnds
#print axioms joinEnds
#print axioms sortedRounds
#print axioms rankSchedule
end Three
