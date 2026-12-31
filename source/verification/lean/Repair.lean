import Cover
/- S.A.I.L. • Michael S. Moniz • Astra • 30 December 2026.
   Seven Units §3. Convert a local table to a repair on actual task labels. -/
namespace Three
variable {T : Type} {G : List T} {a b : T → Int}

def LocalFact (q : Nat) : Prop :=
  ∀ u : List Nat, u.Perm (orders q) → ∀ B, Adm q B → Passes q B (cast u)

theorem realize {V : Type} [Inhabited V] (nd : G.Nodup) (L : List V)
    (len : L.length = G.length) : ∃ f : T → V, G.map f = L := by
  classical
  induction G generalizing L with
  | nil =>
    have : L = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨fun _ => default, by simp [this]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    cases L with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨f,hf⟩ := ih hn vs (by simpa using len)
      let g := fun u => if u = x then v else f u
      have he : xs.map g = xs.map f := by
        apply List.map_congr_left
        intro u hu
        have h : u ≠ x := by intro e; subst u; contradiction
        simp [g,h]
      exact ⟨g, by rw [List.map_cons,he,hf]; simp [g]⟩

theorem rankOrder (ha : Unique G a) (pos : ∀ x ∈ G, 1 ≤ a x) (nd : G.Nodup) :
    ∃ f : T → Nat, (G.map f).Perm (orders G.length) ∧ ∀ x ∈ G, (f x : Int) ≤ a x := by
  obtain ⟨D,p,hd⟩ := ordered ha
  have hp := p.trans (List.reverse_perm D).symm
  have inc : D.reverse.Pairwise (fun x y => a x < a y) := List.pairwise_reverse.mpr hd
  obtain ⟨f,hf⟩ := realize (hp.nodup_iff.mp nd) (orders G.length)
    (by simp [orders,hp.length_eq])
  refine ⟨f, by rw [← hf]; exact hp.map f, ?_⟩
  have lb : ∀ i (h : i < D.reverse.length), (i : Int)+1 ≤ a D.reverse[i] := by
    intro i
    induction i with
    | zero =>
      intro h
      simpa using pos _ (hp.mem_iff.mpr (List.getElem_mem h))
    | succ i ih =>
      intro h
      have := ih (by omega)
      have := List.pairwise_iff_getElem.mp inc i (i+1) (by omega) h (by omega)
      omega
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mp hx)
  have he : f D.reverse[i] = i+1 := by
    have h : i < (D.reverse.map f).length := by simpa using hi
    have e := congrArg (fun l : List Nat => l[i]?) hf
    have h' : i < (orders G.length).length := by rw [← hf]; exact h
    dsimp at e
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h'] at e
    simpa [orders] using e
  rw [he]
  have := lb i hi
  omega

def clipList (G : List T) (b : T → Int) : List Int :=
  (List.range G.length).map (fun i =>
    max (at_ (G.map b) i) ((i : Int)+1-G.length))

theorem atMap (f : T → Int) {i : Nat} (hi : i < G.length) :
    at_ (G.map f) i = f G[i] := by
  simp [at_, List.getD_eq_getElem?_getD,hi]

theorem clipAt (b : T → Int) {i : Nat} (hi : i < G.length) :
    at_ (clipList G b) i = max (b G[i]) ((i : Int)+1-G.length) := by
  unfold clipList
  rw [atMap _ (by simpa using hi), List.getElem_range]
  exact congrArg (fun v => max v ((i : Int)+1-G.length)) (atMap b hi)

theorem clipAdm (inc : G.Pairwise (fun x y => b x < b y))
    (low : ∀ i (hi : i < G.length), b G[i] ≤ (i : Int)) :
    Adm G.length (clipList G b) := by
  refine ⟨by simp [clipList], ?_, ?_, ?_⟩
  · intro i h
    have hi : i < G.length := by omega
    have := List.pairwise_iff_getElem.mp inc i (i+1) hi h (by omega)
    rw [clipAt b hi,clipAt b h]
    omega
  · intro i h
    rw [clipAt b h]
    omega
  · intro i h
    have := low i h
    rw [clipAt b h]
    omega

theorem countLabels {u : T → Int} {v : Nat → Int} {t : Int}
    (eqn : ∀ i (h : i < G.length), u G[i] = v i)
    (hc : Counts (List.range G.length) v t) : Counts G u t := by
  have he : G.map u = (List.range G.length).map v := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    exact eqn i (by simpa using hi)
  intro j hj ht
  have h := congrArg (List.countP (fun x : Int => decide (x ≤ (j : Int)))) he
  simp only [List.countP_map,Function.comp_def] at h
  rw [h]
  exact hc j hj ht

/-- A local row can be embedded in any common middle row agreeing on G.
    The group may be in a different order from its occurrence in the task list. -/
def Ready (G : List T) (a b y : T → Int) : Prop :=
  Row G y ∧ (∀ x ∈ G, b x ≤ y x) ∧
  ∀ (s L : List T) (d w : T → Int), L.Sublist s → G.Perm L →
    (∀ x ∈ G, w x = y x) → (∀ x ∈ s, x ∉ G → w x ≤ b x) → EndCert s a b d w

theorem repair (nd : G.Nodup) (ha : Unique G a) (pos : ∀ x ∈ G, 1 ≤ a x)
    (inc : G.Pairwise (fun x y => b x < b y))
    (low : ∀ i (hi : i < G.length), b G[i] ≤ (i : Int))
    (fact : 0 < G.length → LocalFact G.length) :
    ∃ y : T → Int, Ready G a b y := by
  by_cases h0 : G = []
  · subst G
    refine ⟨b, ⟨by simp [Unique], by simp⟩, by simp, ?_⟩
    intro s L d w _ _ _ rest
    exact emptyEnd (fun x hx => rest x hx (by simp))
  obtain ⟨f,hf,fa⟩ := rankOrder ha pos nd
  obtain ⟨Y,t,⟨len,yn,yr⟩,dom,moved,_,hc⟩ :=
    fact (List.length_pos_iff.mpr h0) _ hf _ (clipAdm inc low)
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
  refine ⟨y, ⟨by unfold Unique; rw [hy]; exact yn, fun x hx => (localData x hx).1⟩,
    fun x hx => Int.le_trans (localData x hx).2.1 (localData x hx).2.2.1, ?_⟩
  intro s L d w sub p agree rest
  refine ⟨L,A,B,t,sub,?_,?_,?_,?_⟩
  · intro x hx
    have h := p.mem_iff.mpr hx
    exact ⟨fa x h,(localData x h).2.1⟩
  · intro x hx
    have h := p.mem_iff.mpr hx
    rw [agree x h]
    exact (localData x h).2.2.2
  · have h : Counts G (fun x => w x + B x - A x) t := by
      refine countLabels ?_ hc
      intro i hi
      rw [agree _ (List.getElem_mem hi),hyi i hi,hBi i hi,hAi i hi]
    intro j hj ht
    rw [← p.countP_eq]
    exact h j hj ht
  · intro x hx h
    exact Or.inl (rest x hx (fun h' => h (p.mem_iff.mp h')))

#print axioms rankOrder
#print axioms clipAdm
#print axioms countLabels
#print axioms repair
end Three
