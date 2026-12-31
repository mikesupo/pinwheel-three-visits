import Std
/- Three visits. S.A.I.L. • Michael S. Moniz • 26 Dec 2026.
   The three coordinate lists need only be separately injective. -/
namespace Three
variable {T : Type} {s : List T} {a b c d m : T → Int} {n : Int}

def total (f : T → Int) : List T → Int
  | [] => 0
  | x :: xs => f x + total f xs

def tri : Nat → Int
  | 0 => 0
  | k+1 => tri k + k + 1

def Unique (s : List T) (f : T → Int) := (s.map f).Nodup

def Row (s : List T) (f : T → Int) :=
  Unique s f ∧ ∀ i ∈ s, 1 ≤ f i ∧ f i ≤ (s.length : Int)

theorem total_perm (f : T → Int) {t : List T} (p : s.Perm t) :
    total f s = total f t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem total_sub (u v : T → Int) (t : List T) :
    total (fun i => u i - v i) t = total u t - total v t := by
  induction t with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

theorem total_le (h : ∀ i ∈ s, a i ≤ b i) : total a s ≤ total b s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih fun i hi => h i (by simp [hi])
    simp only [total]; omega

def Desc (s : List T) (f : T → Int) := s.Pairwise fun i j => f i > f j

theorem ordered (hu : Unique s a) : ∃ t, s.Perm t ∧ Desc t a := by
  let le := fun i j => decide (a i ≥ a j)
  have h := List.sorted_mergeSort (le := le)
    (by simp [le]; intros; omega) (by simp [le]; intros; omega) s
  have hp := List.mergeSort_perm s le
  have hn := (hp.map a).nodup_iff.mpr hu
  unfold List.Nodup at hn
  rw [List.pairwise_map] at hn
  refine ⟨_, hp.symm, (h.and hn).imp ?_⟩
  intro i j hij
  simp [le] at hij
  omega

theorem lower (hd : Desc s a) (lo : ∀ i ∈ s, 1 ≤ a i) :
    tri s.length ≤ total a s ∧ ∀ z : Int, 1 ≤ z → (∀ i ∈ s, a i < z) → s.length < z := by
  induction s with
  | nil => simp [tri, total]; omega
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨hs, hb⟩ := ih ht (fun i hi => lo i (by simp [hi]))
    have he := hb (a x) (lo x (by simp)) hx
    simp only [List.length_cons, tri, total]
    exact ⟨by omega, fun z _ hz => by have := hz x (by simp); omega⟩

theorem low (hu : Unique s a) (lo : ∀ i ∈ s, 1 ≤ a i) :
    tri s.length ≤ total a s := by
  obtain ⟨t, hp, hd⟩ := ordered hu
  rw [hp.length_eq, total_perm a hp]
  exact (lower hd fun i hi => lo i (hp.mem_iff.mpr hi)).1

theorem upper (hd : Desc s b) (hi : ∀ i ∈ s, b i < (s.length : Int)) :
    total b s ≤ tri s.length - s.length := by
  induction s with
  | nil => simp [tri,total]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
    have h := hi x (by simp)
    rw [List.length_cons] at h
    have := ih ht (fun i hi => by have := hx i hi; omega)
    simp only [List.length_cons, tri,total]; omega

theorem high (hu : Unique s b) (hi : ∀ i ∈ s, b i < (s.length : Int)) :
    total b s ≤ tri s.length - s.length := by
  obtain ⟨t, hp, hd⟩ := ordered hu
  rw [hp.length_eq, total_perm b hp]
  exact upper hd fun i hit => by rw [← hp.length_eq]; exact hi i (hp.mem_iff.mpr hit)

theorem pack_aux (hd : Desc s c) (hi : ∀ i ∈ s, c i ≤ (s.length : Int)) :
    ∃ q, Row s q ∧ ∀ i ∈ s, c i ≤ q i := by
  classical
  induction s with
  | nil => exact ⟨c, by simp [Row,Unique], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
    have h := hi x (by simp)
    rw [List.length_cons] at h
    obtain ⟨q, ⟨hu,hq⟩, hc⟩ := ih ht fun i hit => by have := hx i hit; omega
    let f := fun i => if i = x then (xs.length : Int)+1 else q i
    have he : ∀ i ∈ xs, f i = q i := by
      intro i hit
      have : i ≠ x := by intro hi; subst i; have := hx x hit; omega
      simp [f, this]
    have hf : f x = (xs.length : Int)+1 := by simp [f]
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · unfold Unique
      rw [List.map_cons, List.nodup_cons, List.map_congr_left he]
      refine ⟨?_, hu⟩
      intro hq'
      obtain ⟨i, hit, hi⟩ := List.mem_map.mp hq'
      have := hq i hit; omega
    · simp only [List.length_cons]
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · omega
      · have := hq i hit; rw [he i hit]; omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · omega
      · rw [he i hit]; exact hc i hit

theorem pack (hu : Unique s c) (hi : ∀ i ∈ s, c i ≤ (s.length : Int)) :
    ∃ q, Row s q ∧ ∀ i ∈ s, c i ≤ q i := by
  obtain ⟨t, hp, hd⟩ := ordered hu
  obtain ⟨q, ⟨hq,hb⟩, hc⟩ := pack_aux hd fun i hit => by
    rw [← hp.length_eq]; exact hi i (hp.mem_iff.mpr hit)
  exact ⟨q, ⟨(hp.map q).nodup_iff.mpr hq, fun i hit => by
    rw [hp.length_eq]; exact hb i (hp.mem_iff.mp hit)⟩,
    fun i hit => hc i (hp.mem_iff.mp hit)⟩

-- Entries are listed from the largest new column down to column one.
def Ranked (b m : T → Int) : List T → Prop
  | [] => True
  | x :: xs => m x = (xs.length : Int)+1 ∧ b x ≤ m x ∧
      (∀ j ∈ xs, b j < b x) ∧ Ranked b m xs

theorem ranks (h : Ranked b m s) :
    total m s = tri s.length ∧ total b s ≤ total m s ∧
    (∀ i ∈ s, 1 ≤ m i ∧ m i ≤ (s.length : Int) ∧ b i ≤ m i ∧
      (b i < m i → m i ≤ total m s - total b s)) ∧
    (s ≠ [] → ∃ e ∈ s, m e = 1) ∧
    (∀ z : Int, z ≤ (s.length : Int) → (∀ i ∈ s, b i < z) →
      total b s ≤ total m s - s.length) := by
  induction s with
  | nil => simp [total,tri]
  | cons x xs ih =>
    obtain ⟨hx, hb, hq, ht⟩ := h
    obtain ⟨he, hl, hi, ho, hk⟩ := ih ht
    simp only [List.length_cons, tri, total]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro i hit
      rcases List.mem_cons.mp hit with hix | hix
      · subst i
        refine ⟨by omega, by omega, hb, ?_⟩
        intro hlt
        have := hk (b x) (by omega) hq
        omega
      · obtain ⟨hu,hv,hw,hy⟩ := hi i hix
        exact ⟨hu, by omega, hw, fun hlt => by have := hy hlt; omega⟩
    · intro _
      by_cases h0 : xs = []
      · exact ⟨x, by simp, by simp [h0] at hx; exact hx⟩
      obtain ⟨e, hmem, hey⟩ := ho h0
      exact ⟨e,by simp [hmem],hey⟩
    · intro z hz ht'
      have := ht' x (by simp)
      have := hk (b x) (by omega) hq
      omega

theorem transformed {q : T → Int} {g : Int → Int} (hu : Unique s q)
    (hin : ∀ x ∈ s, ∀ y ∈ s, g (q x) = g (q y) → q x = q y) :
    Unique s (fun i => g (q i)) := by
  unfold Unique List.Nodup at *
  rw [List.pairwise_map] at hu ⊢
  exact hu.imp_of_mem (fun {x y} hx hy hn he => hn (hin x hx y hy he))

theorem unique_inj {i j : T} (hu : Unique s c)
    (hi : i ∈ s) (hj : j ∈ s) (he : c i = c j) : i = j := by
  induction s with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hi with rfl | hi'
    · rcases List.mem_cons.mp hj with rfl | hj
      · rfl
      · exact False.elim (hn (List.mem_map.mpr ⟨j,hj,he.symm⟩))
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact False.elim (hn (List.mem_map.mpr ⟨i,hi',he⟩))
      · exact ih ht hi' hj

theorem repaired {v : T → Int} {e : T} (hu : Unique s c)
    (hi : ∀ i ∈ s, c i ≤ (s.length : Int))
    (he : e ∈ s) (hv : v e ≤ 1)
    (hb : ∀ i ∈ s, v i ≤ c i ∨ v i ≤ 2) :
    ∃ q, Row s q ∧ ∀ i ∈ s, v i ≤ q i := by
  obtain ⟨q, ⟨hq, hr⟩, hc⟩ := pack hu hi
  let g := fun x : Int => if x = 1 then q e else if x = q e then 1 else x
  by_cases ok : ∀ i ∈ s, v i ≤ q i
  · exact ⟨q, ⟨hq,hr⟩, ok⟩
  have e2 : 2 ≤ q e := by
    have := hr e he
    apply Classical.byContradiction
    intro h
    apply ok
    intro i hit
    have hiq := hr i hit
    have hcv := hb i hit
    have hci := hc i hit
    have same : q i = q e → i = e := by
      exact unique_inj hq hit he
    by_cases hs : q i = q e
    · rw [same hs]; omega
    omega
  refine ⟨fun i => g (q i), ⟨transformed hq ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    simp only [g]; (repeat' first | split | omega)
  · intro i hit
    have := hr i hit
    have := hr e he
    simp only [g]; (repeat' first | split | omega)
  · intro i hit
    have := hr i hit
    have := hb i hit
    have := hc i hit
    by_cases hs : q i = q e
    · have same : i = e := unique_inj hq hit he hs
      subst i
      simp only [g]; (repeat' first | split | omega)
    simp only [g]; (repeat' first | split | omega)

variable {P : T} {L R : List T}

structure Data (s : List T) (a b c d : T → Int) : Prop where
  fst : Unique s a
  mid : Unique s b
  last : Unique s c
  valid : ∀ i ∈ s, 1 ≤ a i ∧ c i ≤ (s.length : Int) ∧
      a i + d i ≤ b i ∧ b i + d i ≤ c i

structure Side (s : List T) (P : T) (L : List T) (b m : T → Int) : Prop where
  incl : (P :: L).Sublist s
  ranked : Ranked b m L
  center : m P = (L.length : Int)+1
  rest : ∀ i ∈ s, i ≠ P → i ∉ L → m i ≤ b i

theorem sub_unique {t : List T} (p : t.Sublist s) (hu : Unique s a) :
    Unique t a := by
  exact List.Nodup.sublist (p.map a) hu

theorem side_bound (z : Data s a b c d) (r : Side s P L b m) :
    0 ≤ -total d L := by
  have sub := r.incl
  have ss : L.Sublist s := List.Sublist.trans (List.sublist_cons_self _ _) sub
  have h1 := low (sub_unique ss z.fst) fun i hi => (z.valid i (ss.subset hi)).1
  have h2 : total d L ≤ total (fun i => b i - a i) L :=
    total_le fun i hi => by have := z.valid i (ss.subset hi); omega
  rw [total_sub] at h2
  obtain ⟨h3,h4,_⟩ := ranks r.ranked
  omega

theorem side (z : Data s a b c d) (r : Side s P L b m)
    (budget : -total d L ≤ 2) :
    ∃ q, Row s q ∧ ∀ i ∈ s, m i + d i ≤ q i := by
  have sub := r.incl
  have ss : L.Sublist s := List.Sublist.trans (List.sublist_cons_self _ _) sub
  have hp : P ∈ s := sub.subset (by simp)
  have h1 := low (sub_unique ss z.fst) fun i hi => (z.valid i (ss.subset hi)).1
  have h2 : total d L ≤ total (fun i => b i - a i) L :=
    total_le fun i hi => by have := z.valid i (ss.subset hi); omega
  rw [total_sub] at h2
  obtain ⟨h3,h4,hr,ho,_⟩ := ranks r.ranked
  have hP := r.center
  by_cases ok : ∀ i ∈ s, m i ≤ b i
  · obtain ⟨q,hq,hb⟩ := pack z.last (fun i hi => (z.valid i hi).2.1)
    exact ⟨q,hq,fun i hi => by have := hb i hi; have := ok i hi; have := z.valid i hi; omega⟩
  have hex : ∃ e ∈ s, m e + d e ≤ 1 := by
    by_cases h0 : L = []
    · subst L
      simp at hP
      have := z.valid P hp
      have hn : ¬ m P ≤ b P := fun he => ok fun i hi => by
        by_cases hh : i = P
        · subst i; exact he
        exact r.rest i hi hh (by simp)
      exact ⟨P,hp,by omega⟩
    obtain ⟨e,he,hey⟩ := ho h0
    have hx := ss.subset he
    have := z.valid e hx
    have := hr e he
    exact ⟨e,hx,by omega⟩
  obtain ⟨e, he, hv⟩ := hex
  apply repaired z.last (fun i hi => (z.valid i hi).2.1) he hv
  intro i hit
  have := z.valid i hit
  by_cases h : m i ≤ b i
  · left; omega
  right
  by_cases hi : i = P
  · subst i
    have la := low (sub_unique sub z.fst) fun j hj => (z.valid j (sub.subset hj)).1
    have ub := high (sub_unique sub z.mid) (by
      intro j hj
      rw [List.length_cons]
      rcases List.mem_cons.mp hj with hjp | hjl
      · subst j; omega
      · have := hr j hjl; omega)
    simp only [List.length_cons, total] at la ub
    omega
  have hl : i ∈ L := Classical.byContradiction fun hn => h (r.rest i hit hi hn)
  have hm := (hr i hl).2.2.2 (by omega)
  omega

def flip (n : Int) (u : T → Int) : T → Int := fun i => n+1-u i

theorem mirror (z : Data s a b c d) (hn : n = (s.length : Int)) :
    Data s (flip n c) (flip n b) (flip n a) d := by
  refine ⟨transformed (g := fun x => n+1-x) z.last ?_,
          transformed (g := fun x => n+1-x) z.mid ?_,
          transformed (g := fun x => n+1-x) z.fst ?_, ?_⟩
  · intro x _ y _ he; dsimp at he; omega
  · intro x _ y _ he; dsimp at he; omega
  · intro x _ y _ he; dsimp at he; omega
  intro i hi
  have := z.valid i hi
  simp only [flip]; omega

theorem ranked_congr {q : T → Int} (h : Ranked b m s)
    (he : ∀ i ∈ s, q i = m i) : Ranked b q s := by
  induction s with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hm,hb,hd,ht⟩ := h
    have := he x (by simp)
    exact ⟨by omega, by omega, hd, ih ht fun i hi => he i (by simp [hi])⟩

theorem number (hd : Desc s b) (hb : ∀ i ∈ s, b i ≤ (s.length : Int)) :
    ∃ m, Ranked b m s := by
  classical
  induction s with
  | nil => exact ⟨b,trivial⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hd
    have := hb x (by simp)
    rw [List.length_cons] at this
    obtain ⟨q,hq⟩ := ih ht fun i hi => by have := hx i hi; omega
    let m := fun i => if i = x then (xs.length : Int)+1 else q i
    have hm : m x = (xs.length : Int)+1 := by simp [m]
    refine ⟨m,hm,by omega,hx,ranked_congr hq ?_⟩
    intro i hi
    have hne : i ≠ x := by intro hi'; subst i; have := hx x hi; omega
    simp [m,hne]

theorem rank_desc (h : Ranked b m s) : Desc s m := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx,_,_,ht⟩ := h
    refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
    intro i hi
    have := (ranks ht).2.2.1 i hi
    omega

theorem divide (hd : Desc s b) :
    ∃ L R, s.Perm (L ++ R) ∧ (∀ i ∈ L, b i ≤ (L.length : Int)) ∧
      (∀ i ∈ R, (L.length : Int)+2 ≤ b i) := by
  induction s with
  | nil => exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hd
    by_cases h : b x ≤ (xs.length : Int)+1
    · refine ⟨x::xs,[],by simp,?_,by simp⟩
      intro i hi
      rw [List.length_cons]
      rcases List.mem_cons.mp hi with hh | hh
      · subst i; omega
      · have := hx i hh; omega
    obtain ⟨l,r,hp,hl,hr⟩ := ih ht
    have he := hp.length_eq
    rw [List.length_append] at he
    refine ⟨l,x::r,(hp.cons x).trans ?_,hl,?_⟩
    · exact List.perm_cons_append_cons x (List.Perm.refl _)
    intro i hi
    rcases List.mem_cons.mp hi with hh | hh
    · subst i; omega
    exact hr i hh

theorem data_perm {t : List T} (z : Data s a b c d) (h : s.Perm t) : Data t a b c d :=
  ⟨(h.map a).nodup_iff.mp z.fst,(h.map b).nodup_iff.mp z.mid,(h.map c).nodup_iff.mp z.last,
   fun i hi => by rw [← h.length_eq]; exact z.valid i (h.mem_iff.mpr hi)⟩

def Rounds (s : List T) (d : T → Int) :=
  ∃ x y z, Row s x ∧ Row s y ∧ Row s z ∧
    ∀ i ∈ s, x i + d i ≤ y i ∧ y i + d i ≤ z i

theorem row_perm {t : List T} (h : s.Perm t) (u : Row s m) : Row t m :=
  ⟨(h.map m).nodup_iff.mp u.1, fun i hi => by
    rw [← h.length_eq]; exact u.2 i (h.mem_iff.mpr hi)⟩

theorem middle (dl : Desc L b) (dr : Desc R (flip n b))
    (u : Unique (P :: (L ++ R)) b)
    (hn : n = ((P :: (L ++ R)).length : Int))
    (hl : ∀ i ∈ L, b i ≤ (L.length : Int))
    (hr : ∀ i ∈ R, (L.length : Int)+2 ≤ b i) :
    ∃ m, Row (P :: (L ++ R)) m ∧ Side (P :: (L ++ R)) P L b m ∧
      Side (P :: (L ++ R)) P R (flip n b) (flip n m) := by
  classical
  simp only [List.length_cons, List.length_append] at hn
  obtain ⟨l,rl⟩ := number dl hl
  obtain ⟨r,rr⟩ := number dr (by
    intro i hi
    have := hr i hi
    unfold flip; omega)
  let m := fun i => if i = P then (L.length : Int)+1 else if i ∈ L then l i else n+1-r i
  have hp : m P = (L.length : Int)+1 := by simp [m]
  have hq : flip n m P = (R.length : Int)+1 := by unfold flip; omega
  unfold Unique List.Nodup at u
  rw [List.pairwise_map,List.pairwise_cons,List.pairwise_append] at u
  have ml : Ranked b m L := by
    apply ranked_congr rl
    intro i hi
    have hx : i ≠ P := by intro he; subst i; exact u.1 P (by simp [hi]) rfl
    simp [m,hx,hi]
  have mr : Ranked (flip n b) (flip n m) R := by
    apply ranked_congr rr
    intro i hi
    have hx : i ≠ P := by intro he; subst i; exact u.1 P (by simp [hi]) rfl
    have hy : i ∉ L := fun he => u.2.2.2 i he i hi rfl
    simp only [flip,m,if_neg hx,if_neg hy]; omega
  have lt := (ranks ml).2.2.1
  have rt := (ranks mr).2.2.1
  unfold flip at rt
  refine ⟨m,⟨?_,?_⟩,⟨(List.sublist_append_left L R).cons₂ P,ml,hp,?_⟩,
    ⟨(List.sublist_append_right L R).cons₂ P,mr,hq,?_⟩⟩
  · unfold Unique List.Nodup
    rw [List.pairwise_map,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,(rank_desc ml).imp (fun hh => by omega),?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · have := lt i h; omega
      · have := rt i h; omega
    · apply (rank_desc mr).imp
      intro i j hij
      unfold flip at hij; omega
    · intro i hi j hj
      have := lt i hi; have := rt j hj; omega
  · intro i hi
    simp only [List.length_cons,List.length_append]
    rcases List.mem_cons.mp hi with h | h
    · subst i; omega
    rcases List.mem_append.mp h with h' | h'
    · have := lt i h'; omega
    · have := rt i h'; omega
  · intro i hi he hl'
    have hr' : i ∈ R := by simp [he,hl'] at hi; exact hi
    have := rt i hr'; omega
  · intro i hi he hr'
    have hl' : i ∈ L := by simp [he,hr'] at hi; exact hi
    have := lt i hl'; unfold flip; omega

theorem total_append (f : T → Int) (l r : List T) :
    total f (l ++ r) = total f l + total f r := by
  induction l with
  | nil => simp [total]
  | cons _ _ ih => simp only [List.cons_append,total,ih]; omega

theorem both_sides (z : Data (P :: s) a b c d)
    (budget : ∀ L R, s.Perm (L ++ R) →
      (∀ i ∈ L, b i ≤ (L.length : Int)) →
      (∀ i ∈ R, (L.length : Int)+2 ≤ b i) →
      0 ≤ -total d L → 0 ≤ -total d R →
      -total d L ≤ 2 ∧ -total d R ≤ 2) :
    Rounds (P :: s) d := by
  let n := ((P :: s).length : Int)
  obtain ⟨t,ht,dt⟩ := ordered (sub_unique (List.sublist_cons_self P s) z.mid)
  obtain ⟨l,r,hs,hl,hr⟩ := divide dt
  have hu := data_perm z ((ht.trans hs).cons P)
  obtain ⟨L,hL,dl⟩ := ordered (sub_unique
    ((List.sublist_append_left l r).trans (List.sublist_cons_self _ _)) hu.mid)
  obtain ⟨R,hR,dr⟩ := ordered (sub_unique
    ((List.sublist_append_right l r).trans (List.sublist_cons_self _ _))
      (mirror hu (n := n) (by unfold n; rw [((ht.trans hs).cons P).length_eq])).mid)
  have hs' := (ht.trans hs).trans (hL.append hR)
  have perm := hs'.cons P
  have hn : n = ((P :: (L ++ R)).length : Int) := by unfold n; rw [perm.length_eq]
  have hl' : ∀ i ∈ L, b i ≤ (L.length : Int) := fun i hi => by
    rw [← hL.length_eq]; exact hl i (hL.mem_iff.mpr hi)
  have hr' : ∀ i ∈ R, (L.length : Int)+2 ≤ b i := fun i hi => by
    rw [← hL.length_eq]; exact hr i (hR.mem_iff.mpr hi)
  have w := data_perm z perm
  have w' := mirror w hn
  obtain ⟨m,hm,sl,sr⟩ := middle dl dr w.mid hn hl' hr'
  obtain ⟨bl,br⟩ := budget L R hs' hl' hr' (side_bound w sl) (side_bound w' sr)
  obtain ⟨y,hy,hc⟩ := side w sl bl
  obtain ⟨x,hx,ha⟩ := side w' sr br
  have hx' : Row (P :: (L ++ R)) (flip n x) := by
    refine ⟨transformed (g := fun v => n+1-v) hx.1 ?_,?_⟩
    · intro i _ j _ he; dsimp at he; omega
    intro i hi
    have := hx.2 i hi; unfold flip; omega
  refine ⟨flip n x,m,y,row_perm perm.symm hx',row_perm perm.symm hm,
    row_perm perm.symm hy,?_⟩
  intro i hi
  have hit := perm.mem_iff.mp hi
  have := ha i hit
  exact ⟨by unfold flip at *; omega, hc i hit⟩

theorem two_units (z : Data (P :: s) a b c d)
    (budget : -total d s ≤ 2) : Rounds (P :: s) d := by
  apply both_sides z
  intro L R hp _ _ hl hr
  rw [total_perm d hp,total_append] at budget
  omega


-- Times are one-based. Cross-visit collisions between different phases
-- need not be forbidden in the input. This gives a stronger implication.
def Times (s : List T) (x y z f : T → Int) :=
  Unique s x ∧ Unique s y ∧ Unique s z ∧
  ∀ i ∈ s, 1 ≤ x i ∧ z i ≤ 3*(s.length : Int) ∧
    x i + f i ≤ y i ∧ y i + f i ≤ z i

theorem schedule {x y z f : T → Int} (h : Times (P :: s) x y z f)
    (budget : total (fun i => ((P :: s).length : Int) - f i) s ≤ 2) :
    ∃ u v w, Row (P :: s) u ∧ Row (P :: s) v ∧ Row (P :: s) w ∧
      ∀ i ∈ P :: s, u i + f i ≤ ((P :: s).length : Int) + v i ∧
        ((P :: s).length : Int) + v i + f i ≤ 2*((P :: s).length : Int) + w i := by
  let k : Int := (P :: s).length
  let d := fun i => f i - k
  have data : Data (P :: s) x (fun i => y i - k) (fun i => z i - 2*k) d := by
    refine ⟨h.1,transformed (g := fun v => v-k) h.2.1 ?_,
      transformed (g := fun v => v-2*k) h.2.2.1 ?_,?_⟩
    · intro i _ j _ he; dsimp at he; omega
    · intro i _ j _ he; dsimp at he; omega
    intro i hi
    have := h.2.2.2 i hi
    unfold d k; omega
  have bgt : -total d s ≤ 2 := by
    change total (fun i => k - f i) s ≤ 2 at budget
    unfold d
    rw [total_sub (fun _ => k) f] at budget
    rw [total_sub f (fun _ => k)]
    omega
  obtain ⟨u,v,w,hu,hv,hw,hg⟩ := two_units data bgt
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  intro i hi
  have := hg i hi
  unfold d k at this; omega

#print axioms both_sides
#print axioms two_units
#print axioms schedule
end Three