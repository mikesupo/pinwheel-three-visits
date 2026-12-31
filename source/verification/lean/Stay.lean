import Scope
/- S.A.I.L. • Michael S. Moniz • Astra • 30 Dec 2026. §4.1, one side.
   Keep the threshold of two for the pivot, even if the strict prefix
   is empty. An entirely empty side needs only a threshold of one. -/
namespace Three
variable {T : Type} {G : List T} {a b d y : T → Int}

def limitOf (G : List T) : Int := if G.length = 0 then 1 else 2

def Wide (G : List T) (a b y : T → Int) : Prop :=
  Row G y ∧ (∀ x ∈ G, b x ≤ y x) ∧
  ∀ (s : List T) (d w : T → Int), (G.Sublist s ∨ G.reverse.Sublist s) →
    (∀ x ∈ G, w x = y x) →
    (∀ x ∈ s, x ∉ G → w x ≤ b x ∨ w x + d x ≤ limitOf G) → EndCert s a b d w

def Core2 (G : List T) (a b y : T → Int) : Prop :=
  Row G y ∧ (∀ x ∈ G, b x ≤ y x) ∧
  ∃ (A B : T → Int) (t : Int), 2 ≤ t ∧
    (∀ i ∈ G, A i ≤ a i ∧ b i ≤ B i) ∧
    (∀ i ∈ G, b i < y i → y i + B i - A i ≤ t) ∧
    Counts G (fun i => y i + B i - A i) t

theorem embedCore {X : List T} {l : T → Int} (core : Core2 X a b l) (sub : X.Sublist G)
    (row : Row G y) (eq : ∀ x ∈ X, y x = l x) (same : ∀ x ∈ G, x ∉ X → y x = b x) :
    Wide G a b y := by
  refine ⟨row,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ X
    · rw [eq x h]; exact core.2.1 x h
    · rw [same x hx h]; omega
  intro s d w incl agree rest
  have sub' : ∃ L, L.Sublist s ∧ X.Perm L := by
    rcases incl with t|t
    · exact ⟨X,sub.trans t,.refl _⟩
    · exact ⟨X.reverse,sub.reverse.trans t,(List.reverse_perm X).symm⟩
  obtain ⟨L,hL,p⟩ := sub'
  obtain ⟨A,B,t,ht,hb,hm,hc⟩ := core.2.2
  have hw : ∀ i ∈ X, w i = l i := fun i hi => (agree i (sub.subset hi)).trans (eq i hi)
  refine ⟨L,A,B,t,hL,fun i hi => hb i (p.mem_iff.mpr hi),?_,?_,?_⟩
  · intro i hi
    have h := p.mem_iff.mpr hi
    rw [hw i h]; exact hm i h
  · intro j hj h
    rw [← p.countP_eq]
    apply Nat.le_trans (hc j hj h)
    apply List.countP_mono_left
    intro i hi he
    dsimp only
    rw [hw i hi]
    exact he
  · intro i hi h
    by_cases hg : i ∈ G
    · left
      rw [agree i hg,same i hg (fun hh => h (p.mem_iff.mp hh))]
      omega
    rcases rest i hi hg with h'|h'
    · exact Or.inl h'
    · right; unfold limitOf at h'; split at h' <;> omega

theorem strictCore (nd : G.Nodup) (ha : Unique G a) (pos : ∀ x ∈ G, 1 ≤ a x)
    (inc : G.Pairwise (fun x y => b x < b y))
    (low : ∀ i (hi : i < G.length), b G[i] ≤ (i : Int))
    (p : 0 < G.length) (le : G.length ≤ 7) :
    ∃ y : T → Int, Core2 G a b y := by
  obtain ⟨f,hf,fa⟩ := rankOrder ha pos nd
  obtain ⟨Y,t,⟨len,yn,yr⟩,dom,moved,two,hc⟩ :=
    (show LocalFact G.length from by
      by_cases he : G.length = 7
      · rw [he]; exact blockFact7
      · exact throughSix _ p (by omega)) _ hf _ (clipAdm inc low)
  obtain ⟨y,hy⟩ := realize nd Y len
  obtain ⟨B,hB⟩ := realize nd (clipList G b) (by simp [clipList])
  let A := fun x => (f x : Int)
  have hyi : ∀ i (h : i < G.length), at_ Y i = y G[i] := by
    intro i h
    rw [← hy,atMap y h]
  have hBi : ∀ i (h : i < G.length), at_ (clipList G b) i = B G[i] := by
    intro i h
    rw [← hB,atMap B h]
  have hAi : ∀ i (h : i < G.length), at_ (cast (G.map f)) i = A G[i] := by
    intro i h
    unfold cast
    rw [List.map_map,atMap _ h]
    rfl
  have localData : ∀ x ∈ G, (1 ≤ y x ∧ y x ≤ (G.length : Int)) ∧
      b x ≤ B x ∧ B x ≤ y x ∧ (b x < y x → y x + B x - A x ≤ t) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hh := yr i hi
    have dd := dom i hi
    have mm := moved i hi
    have cc := clipAt b hi
    rw [hyi i hi] at hh
    rw [hBi i hi,hyi i hi] at dd
    rw [hBi i hi,hyi i hi,hAi i hi] at mm
    rw [hBi i hi] at cc
    exact ⟨hh,by omega,dd,fun _ => mm (by omega)⟩
  refine ⟨y,⟨by unfold Unique; rw [hy]; exact yn,fun x hx => (localData x hx).1⟩,
    fun x hx => Int.le_trans (localData x hx).2.1 (localData x hx).2.2.1,
    A,B,t,two,fun i hi => ⟨fa i hi,(localData i hi).2.1⟩,fun i hi =>
      (localData i hi).2.2.2,?_⟩
  refine countLabels ?_ hc
  intro i hi
  rw [hyi i hi,hBi i hi,hAi i hi]

theorem endDeficit (ha : Unique G a) (pos : ∀ x ∈ G, 1 ≤ a x)
    (gap : ∀ x ∈ G, a x + d x ≤ b x)
    (inc : G.Pairwise (fun x y => b x < b y)) (top : ∀ x ∈ G, b x ≤ (G.length : Int)) :
    0 ≤ -total d G ∧ (-total d G ≤ 7 → ∃ y : T → Int, Wide G a b y) := by
  classical
  have nd : G.Nodup := inc.imp (fun h e => by subst_vars; omega)
  let r := rankOf G b
  have rk : ByRank G r := by
    intro i hi
    unfold r rankOf
    rw [countBelow inc i hi]; omega
  have mono := orderedDiff inc rk
  have rb : ∀ i ∈ G, b i ≤ r i := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
    have hn : G.length-1 < G.length := by omega
    have := top _ (List.getElem_mem hn)
    have := rk (G.length-1) hn
    by_cases e : k = G.length-1
    · subst k; omega
    have := List.pairwise_iff_getElem.mp mono k (G.length-1) hk hn (by omega)
    omega
  have ur : Unique G r := by
    unfold Unique List.Nodup
    rw [List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [rk i hi,rk j hj]; omega
  have hr : ∀ i ∈ G, 1 ≤ r i ∧ r i ≤ (G.length : Int) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [rk k hk]; omega
  have er : total r G ≤ tri G.length := by
    have us := transformed (g:=fun x => x-1) ur (fun i _ j _ he => by dsimp at he; omega)
    have hi := high us (fun i h => by have := hr i h; dsimp only; omega)
    dsimp only at hi
    have eq := total_sub r (fun _ => 1) G
    have one : ∀ l : List T, total (fun _ => 1) l = (l.length : Int) := by
      intro l; induction l with
      | nil => simp [total]
      | cons _ _ ih => simp only [total,List.length_cons,ih]; omega
    have := one G; omega
  have digit := count_total (u:=fun i => r i - b i) (l:=G) (fun i hi => by have := rb i hi; dsimp only; omega)
  dsimp only at digit
  have de := total_sub r b G
  have ta := low ha pos
  have tb : total a G ≤ total (fun x => b x - d x) G :=
    total_le (fun i hi => by have := gap i hi; omega)
  rw [total_sub] at tb
  refine ⟨by omega,?_⟩
  intro budget
  obtain ⟨X,Y,e,hx,hy⟩ := cut (u:=fun x => b x - r x) mono 0
  have sub : X.Sublist G := by rw [e]; exact List.sublist_append_left _ _
  have le : X.length ≤ 7 := by
    have ex : X.countP (fun i => decide (0 < r i - b i)) = X.length :=
      List.countP_eq_length.mpr (fun i hi => by have := hx i hi; simp; omega)
    have := sub.countP_le (p:=fun i => decide (0 < r i - b i))
    omega
  have lowX : ∀ i (h : i < X.length), b X[i] ≤ (i : Int) := by
    intro i hi
    have := hx _ (List.getElem_mem hi)
    have he : ByRank (X ++ ([] ++ Y)) r := by rw [List.nil_append,← e]; exact rk
    have := (rankParts he).1 i hi
    omega
  have same : ∀ i ∈ G, i ∉ X → b i = r i := by
    intro i hi h
    have := rb i hi
    rw [e] at hi
    have := hy i ((List.mem_append.mp hi).resolve_left h)
    omega
  by_cases h0 : X = []
  · have eq : ∀ i ∈ G, b i = r i := fun i hi => same i hi (by simp [h0])
    have row : Row G b := by
      refine ⟨?_,fun i hi => by rw [eq i hi]; exact hr i hi⟩
      unfold Unique
      rw [List.map_congr_left eq]
      exact ur
    by_cases g0 : G = []
    · rw [g0] at row ⊢
      refine ⟨b,row,fun _ _ => Int.le_refl _,?_⟩
      intro s d w _ _ rest
      refine ⟨[],a,b,1,List.nil_sublist _,by simp,by simp,?_,?_⟩
      · intro j hj ht; omega
      · intro i hi hn; exact rest i hi hn
    have core : Core2 G a b b := by
      refine ⟨row,fun _ _ => Int.le_refl _,a,b,2,by omega,
        fun _ _ => ⟨Int.le_refl _,Int.le_refl _⟩,by intros; omega,?_⟩
      intro j hj ht
      have je : j = 1 := by omega
      subst j
      apply List.countP_pos_iff.mpr
      have gl := List.length_pos_iff.mpr g0
      have mem := List.getElem_mem (l:=G) gl
      refine ⟨G[0],mem,?_⟩
      have := pos _ mem
      rw [decide_eq_true_eq]; dsimp only; rw [eq _ mem,rk 0 gl]; omega
    exact ⟨b,embedCore core (List.Sublist.refl _) row (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
  obtain ⟨l,hl⟩ := strictCore (nd.sublist sub) (sub_unique sub ha)
    (fun i hi => pos i (sub.subset hi)) (inc.sublist sub) lowX (List.length_pos_iff.mpr h0) le
  let y := fun i => if i ∈ X then l i else b i
  have sep := List.pairwise_append.mp (show (X ++ Y).Nodup by rw [← e]; exact nd)
  have yx : ∀ i ∈ X, y i = l i := fun i hi => by simp [y,hi]
  have yy : ∀ i ∈ Y, y i = b i ∧ (X.length : Int) < y i ∧ y i ≤ (G.length : Int) := by
    intro i hi
    have hn : i ∉ X := fun h => sep.2.2 i h i hi rfl
    have hg : i ∈ G := by rw [e]; exact List.mem_append_right _ hi
    have he : ByRank (X ++ ([] ++ Y)) r := by rw [List.nil_append,← e]; exact rk
    simp only [y,if_neg hn,same i hg hn]
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    have posY := (rankParts he).2.2 j hj
    have := hr _ hg
    simp only [List.length_nil] at posY
    refine ⟨trivial,?_,this.2⟩
    omega
  have row : Row G y := by
    constructor
    · unfold Unique List.Nodup
      rw [e,List.pairwise_map,List.pairwise_append]
      have uu := hl.1.1
      unfold Unique List.Nodup at uu
      rw [List.pairwise_map] at uu
      refine ⟨uu.imp_of_mem (fun {i j} hi hj h => by rw [yx i hi,yx j hj]; exact h),?_,?_⟩
      · have ii : Y.Pairwise (fun x z => b x < b z) := by
          rw [e] at inc; exact (List.pairwise_append.mp inc).2.1
        exact ii.imp_of_mem (fun {i j} hi hj h => by rw [(yy i hi).1,(yy j hj).1]; omega)
      · intro i hi j hj
        have := hl.1.2 i hi; have := yy j hj
        rw [yx i hi]; omega
    · intro i hi
      rw [e] at hi
      rcases List.mem_append.mp hi with h|h
      · have := hl.1.2 i h; have := sub.length_le
        rw [yx i h]; omega
      · have := yy i h; omega
  exact ⟨y,embedCore hl sub row yx (fun i _ h => by simp [y,h])⟩
#print axioms endDeficit
end Three
