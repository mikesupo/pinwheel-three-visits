import Join
/- S.A.I.L. • Michael S. Moniz • Astra • 30 Dec 2026.
   Conditional assembly for Seven Units §§1–3. No finite enumeration assumed globally. -/
namespace Three
variable {T : Type} {s G : List T} {a b c d y A B H : T → Int} {t : Int}

def Counts (G : List T) (U : T → Int) (t : Int) : Prop :=
  ∀ j : Nat, 1 ≤ j → (j : Int) < t → j ≤ G.countP (fun i => decide (U i ≤ (j : Int)))

/-- A family of clipped columns B bounded above by H can share a certificate.
    At a coordinate y=H where B can fall, charge H's release minus one.
    The clipped input must make every actual right move strict against B. -/
theorem envelope {free : T → Prop}
    (le : ∀ i ∈ G, B i ≤ H i)
    (fixed : ∀ i ∈ G, B i < H i → free i)
    (dom : ∀ i ∈ G, H i ≤ y i)
    (move : ∀ i ∈ G, b i < y i → B i < y i)
    (strict : ∀ i ∈ G, H i < y i → y i + H i - A i ≤ t)
    (equal : ∀ i ∈ G, free i → H i = y i → y i + H i - A i - 1 ≤ t)
    (cert : Counts G (fun i => y i + H i - A i) t) :
    (∀ i ∈ G, b i < y i → y i + B i - A i ≤ t) ∧
      Counts G (fun i => y i + B i - A i) t := by
  constructor
  · intro i hi h
    have := move i hi h
    have := dom i hi
    have := le i hi
    by_cases hs : H i < y i
    · have := strict i hi hs
      omega
    have := equal i hi (fixed i hi (by omega)) (by omega)
    omega
  · intro j hj ht
    apply Nat.le_trans (cert j hj ht)
    apply List.countP_mono_left
    intro i hi h
    have := le i hi
    simp at h ⊢
    omega

def EndCert (s : List T) (a b d y : T → Int) : Prop :=
  ∃ (G : List T) (A B : T → Int) (t : Int), G.Sublist s ∧
    (∀ i ∈ G, A i ≤ a i ∧ b i ≤ B i) ∧
    (∀ i ∈ G, b i < y i → y i + B i - A i ≤ t) ∧
    Counts G (fun i => y i + B i - A i) t ∧
    (∀ i ∈ s, i ∉ G → y i ≤ b i ∨ y i + d i ≤ t)

theorem emptyEnd (h : ∀ i ∈ s, y i ≤ b i) : EndCert s a b d y := by
  refine ⟨[], a, b, 1, List.nil_sublist _, by simp, by simp, ?_, ?_⟩
  · intro j hj ht
    omega
  · exact fun i hi _ => Or.inl (h i hi)

theorem outer (z : Data s a b c d) (e : EndCert s a b d y) :
    ∃ w, Row s w ∧ ∀ i ∈ s, y i + d i ≤ w i := by
  obtain ⟨L,F,K,u,sub,clip,moved,count,rest⟩ := e
  refine transfer (v := fun i => y i + d i) (U := fun i => y i + K i - F i)
    sub z.last (fun i hi => (z.valid i hi).2.1) ?_ count ?_
  · intro i hi
    exact clip_bound _ _ _ _ _ _ (z.valid i (sub.subset hi)).2.2.1
      (clip i hi).1 (clip i hi).2
  · intro i hi
    have hz := z.valid i hi
    dsimp
    by_cases h : y i ≤ b i
    · exact Or.inl (by omega)
    by_cases hl : i ∈ L
    · have := moved i hl (by omega)
      have := clip i hl
      exact Or.inr (by omega)
    exact Or.inr ((rest i hi hl).resolve_left h)

/-- The same middle row must work in both directions. -/
theorem assemble (z : Data s a b c d) (mid : Row s y) (fwd : EndCert s a b d y)
    (rev : EndCert s (flip s.length c) (flip s.length b) d (flip s.length y)) :
    Rounds s d := by
  obtain ⟨w,hw,hg⟩ := outer z fwd
  obtain ⟨x,hx,hk⟩ := outer (mirror z rfl) rev
  refine ⟨flip s.length x,y,w,⟨?_,?_⟩,mid,hw,?_⟩
  · apply transformed (g := fun v => (s.length : Int)+1-v) hx.1
    intro i _ j _ he
    omega
  · intro i hi
    have := hx.2 i hi
    unfold flip
    omega
  · intro i hi
    have := hk i hi
    exact ⟨by unfold flip at *; omega, hg i hi⟩

#print axioms envelope
#print axioms emptyEnd
#print axioms outer
#print axioms assemble
end Three
