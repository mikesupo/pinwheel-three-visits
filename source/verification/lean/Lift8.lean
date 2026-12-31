import Pinned
import Word
/- S.A.I.L. • Michael S. Moniz • Astra. Adapt Repair to the actual width-eight
   ranks, using Claude's rowList. No unrestricted LocalFact 8 is assumed. -/
namespace Three
variable {T : Type} {G : List T} {a b : T → Int} {P : T}

theorem atPin {u : List Nat} {i : Nat} (lim : i < 4)
    (h : u.getD i 0 = i + 5) : pinned u = true := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp only [pinned, Bool.or_eq_true, beq_iff_eq] <;>
    first | exact Or.inr h | exact Or.inl (Or.inr h) | exact Or.inl (Or.inl (Or.inr h)) |
      exact Or.inl (Or.inl (Or.inl h))

theorem orderMap (row : Row G a) : (G.map (fun i => (a i).toNat)).Perm (orders G.length) := by
  obtain ⟨t,p,atRank⟩ := rowList row
  have e : t.map (fun i => (a i).toNat) = orders G.length := by
    apply List.ext_getElem (by simp [orders,p.length_eq])
    intro i hi _
    have h : i < t.length := by simpa using hi
    unfold orders
    rw [List.getElem_map, List.getElem_map,List.getElem_range,atRank i h]
    omega
  rw [← e]
  exact p.symm.map _

theorem repairEight (fact : PinnedFact) (nd : G.Nodup) (ha : Unique G a)
    (inc : G.Pairwise (fun x y => b x < b y))
    (low : ∀ i (hi : i < G.length), b G[i] ≤ (i : Int))
    (len8 : G.length = 8)
    (bd : ∀ i ∈ G, 1 ≤ a i ∧ a i ≤ 8 ∧ 0 ≤ b i)
    (inP : P ∈ G) (diff : b P = a P - 5) :
    ∃ y : T → Int, Ready G a b y := by
  have exactB : ∀ i (hi : i < G.length), b G[i] = (i : Int) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := bd _ (List.getElem_mem hi)
      have := low 0 hi
      omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := List.pairwise_iff_getElem.mp inc i (i+1) (by omega) hi (by omega)
      have := low (i+1) hi
      omega
  let f := fun i => (a i).toNat
  have perm : (G.map f).Perm (orders 8) := by
    rw [← len8]
    exact orderMap ⟨ha,fun i hi => by have := bd i hi; omega⟩
  have pin : pinned (G.map f) = true := by
    have bp := bd P inP
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp inP
    have := exactB i hi
    apply atPin (i:=i) (by omega)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map]
    simp only [Option.getD_some,f]
    omega
  have fixed : clipList G b = fixedB := by
    have hh : fixedB = (List.range G.length).map Int.ofNat := by rw [len8]; rfl
    rw [hh]
    apply List.ext_getElem (by simp [clipList])
    intro i hi _
    have h : i < G.length := by simpa [clipList] using hi
    have := clipAt b h
    unfold at_ at this
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi, exactB i h] at this
    rw [List.getElem_map,List.getElem_range]
    simp only [Option.getD_some] at this
    change (clipList G b)[i] = (i : Int)
    rw [this]; omega
  have hp : Passes G.length (clipList G b) (cast (G.map f)) := by
    rw [len8,fixed]
    exact fact _ perm pin
  have fa : ∀ i ∈ G, (f i : Int) ≤ a i := by
    intro i hi
    have := bd i hi
    unfold f; omega
  obtain ⟨Y,t,⟨len,yn,yr⟩,dom,moved,_,hc⟩ := hp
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

#print axioms repairEight
end Three
