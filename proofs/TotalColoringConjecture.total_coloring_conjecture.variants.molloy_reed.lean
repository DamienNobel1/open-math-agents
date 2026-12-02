import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib
/-! Parent proof by DamienNobel1. Includes the public OMA regular-graph reduction and
the Vizing formalization, copyright 2026 Juan Pablo Traverso Gianini and the Lean Pool contributors,
adapted by grp06. The finite-product concentration proof is copyright 2026 the leaneval-deepseek
contributors (SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9).
These Apache-2.0 sources have been consolidated and their imports adapted to Lean 4.33.1.
License and attribution files accompany the modular sources.
-/
section
namespace MolloyReed.Avoidance
open Finset
variable {X J : Type*} [Fintype X] [DecidableEq X] [DecidableEq J]
def remaining (events : J → Finset X) (s : Finset J) : Finset X := by
  classical
  exact univ.filter (fun x => ∀ j ∈ s, x ∉ events j)
omit [DecidableEq J] in
private theorem mem_remaining (events : J → Finset X) {s : Finset J} {x : X} :
    x ∈ remaining events s ↔ ∀ j ∈ s, x ∉ events j := by classical simp [remaining]
omit [DecidableEq J] in
private theorem anti (events : J → Finset X) {s t : Finset J} (h : s ⊆ t) :
    remaining events t ⊆ remaining events s := by
  intro x hx
  exact (mem_remaining events).mpr (fun j hj => (mem_remaining events).mp hx j (h hj))
private theorem cover (events : J → Finset X) (s d : Finset J) :
    (remaining events (s \ d)).card ≤ (remaining events s).card +
      ∑ j ∈ s ∩ d, (remaining events (s \ d) ∩ events j).card := by
  classical
  let t := remaining events (s \ d)
  have hsub : t ⊆ remaining events s ∪ (s ∩ d).biUnion (fun j => t ∩ events j) := by
    intro x hx
    by_cases h : x ∈ remaining events s
    · exact mem_union_left _ h
    · rw [mem_remaining] at h
      push Not at h
      obtain ⟨j,hj,hbad⟩ := h
      have hd : j ∈ d := by
        by_contra hn
        exact (mem_remaining events).mp hx j (mem_sdiff.mpr ⟨hj,hn⟩) hbad
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hj,hd⟩,mem_inter.mpr ⟨hx,hbad⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
theorem exists_avoiding (events : J → Finset X) (near : J → Finset J)
    (nonempty : 0 < Fintype.card X)
    (rare : ∀ i, 2 * (events i).card < Fintype.card X)
    (load : ∀ i, 4 * (∑ j ∈ near i, (events j).card) ≤ Fintype.card X)
    (negative : ∀ i t, i ∉ t → Disjoint t (near i) →
      (remaining events t ∩ events i).card * Fintype.card X ≤
        (events i).card * (remaining events t).card)
    (allEvents : Finset J) : (remaining events allEvents).Nonempty := by
  classical
  let M := Fintype.card X
  let a (i : J) := (events i).card
  let count (s : Finset J) := (remaining events s).card
  let hit (s : Finset J) (i : J) := (remaining events s ∩ events i).card
  have estimate (s : Finset J) : ∀ i ∉ s, hit s i * M ≤ 2 * a i * count s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i hi
      let n := s \ near i
      let d := s ∩ near i
      have ns : n ⊆ s := sdiff_subset
      have disj : Disjoint n (near i) := disjoint_sdiff_self_left
      have hn := negative i n (fun he => hi (ns he)) disj
      change hit n i * M ≤ a i * count n at hn
      have hncount : count n ≤ 2 * count s := by
        by_cases he : n = s
        · rw [he]; omega
        have hproper : n ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨ns,he⟩
        have hsum : (∑ j ∈ d, hit n j) * M ≤ (∑ j ∈ d, a j) * count n * 2 := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j hj
          have hjn : j ∉ n := fun hmem => (mem_sdiff.mp hmem).2 (mem_inter.mp hj).2
          calc hit n j * M ≤ 2 * a j * count n := ih n hproper j hjn
               _ = _ := by ac_rfl
        have hbudget : 4 * (∑ j ∈ d, a j) ≤ M := by
          refine le_trans (Nat.mul_le_mul_left 4 ?_) (load i)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_inter.mp hj).2) (by intros; omega)
        have htotal := Nat.mul_le_mul_right M (cover events s (near i))
        change count n * M ≤ (count s + ∑ j ∈ d, hit n j) * M at htotal
        rw [Nat.add_mul] at htotal
        have hbig := Nat.mul_le_mul_right 2 (htotal.trans (Nat.add_le_add_left hsum _))
        rw [Nat.add_mul] at hbig
        have hsmall : (∑ j ∈ d, a j) * count n * 2 * 2 ≤ count n * M := by
          calc _ = count n * (4 * ∑ j ∈ d, a j) := by rw [show (4 : ℕ) = 2 * 2 by decide]; ac_rfl
               _ ≤ _ := Nat.mul_le_mul_left _ hbudget
        have hcancel : count n * M ≤ count s * M * 2 := by omega
        exact Nat.le_of_mul_le_mul_right (c := M) (calc
          count n * M ≤ count s * M * 2 := hcancel
          _ = 2 * count s * M := by ac_rfl) nonempty
      have hmon : hit s i ≤ hit n i := card_le_card (inter_subset_inter (anti events ns) (fun _ h => h))
      calc hit s i * M ≤ hit n i * M := Nat.mul_le_mul_right _ hmon
           _ ≤ a i * count n := hn
           _ ≤ a i * (2 * count s) := Nat.mul_le_mul_left _ hncount
           _ = _ := by ac_rfl
  have positive (s : Finset J) : 0 < count s := by
    induction s using Finset.induction_on with
    | empty => simpa [count, remaining] using nonempty
    | @insert i s hi ih =>
      have h := estimate s i hi
      have strict : hit s i < count s := by
        by_contra bad
        have weak := Nat.mul_le_mul_right M (Nat.le_of_not_gt bad)
        have no := Nat.mul_lt_mul_of_pos_right (rare i) ih
        change 2 * a i * count s < M * count s at no
        rw [Nat.mul_comm M] at no
        omega
      have diff : remaining events (insert i s) = remaining events s \ (remaining events s ∩ events i) := by
        ext x
        simp only [mem_remaining, mem_sdiff, mem_inter, Finset.forall_mem_insert]
        tauto
      change 0 < (remaining events (insert i s)).card
      rw [diff, card_sdiff_of_subset inter_subset_left]
      exact Nat.sub_pos_of_lt strict
  exact card_pos.mp (positive allEvents)
end MolloyReed.Avoidance
end
section
namespace MolloyReed.CliquePermutationTable
open scoped Classical
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] {k : ℕ}
theorem pressure (a : ℕ) : ∃ h ≥ 3, 8*h*a^h ≤ (h-1).factorial := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (Nat.eventually_mul_pow_lt_factorial_sub 8 (2*a) 1)
  let h := max n 3
  have grow := (hn h (le_max_left ..)).le
  have power (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have pos : 0 < 2^j := by positivity
      rw [pow_succ]
      omega
  refine ⟨h,le_max_right ..,?_⟩
  calc
    _ ≤ 8*(2^h)*a^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (power h))
    _ = _ := by rw [Nat.mul_assoc,←mul_pow]
    _ ≤ _ := grow
theorem neighbor_budget {s h a θ : ℕ} (apos : 0 < a) (hpos : 0 < h) (sz : k ≤ a*s)
    (factor : 8*h*a^h ≤ (h-1).factorial) (count : θ ≤ h*(2*k*k.choose (h-1))) :
    4*θ ≤ s^h := by
  have choose : (h-1).factorial * k.choose (h-1) ≤ k^(h-1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow ..
  apply Nat.le_of_mul_le_mul_right (c := a^h) _ (pow_pos apos _)
  calc
    _ ≤ (4*(h*(2*k*k.choose (h-1))))*a^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)
    _ = (8*h*a^h)*(k.choose (h-1))*k := by ring
    _ ≤ (h-1).factorial*(k.choose (h-1))*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ factor)
    _ ≤ k^(h-1)*k := Nat.mul_le_mul_right _ choose
    _ = k^h := by rw [←pow_succ]; congr 1; omega
    _ ≤ (a*s)^h := Nat.pow_le_pow_left sz _
    _ = _ := by rw [mul_pow,Nat.mul_comm]
universe u v
end MolloyReed.CliquePermutationTable
end
section
namespace OMA
end OMA
namespace OMA
end OMA
namespace MolloyReed.IndependentExtension
end MolloyReed.IndependentExtension
namespace MolloyReed.IndependentExtension
variable {V C : Type}
def edgeColorAt (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (u v : V) : Option C :=
  if h : G.Adj u v then some (e ⟨s(u, v), h⟩) else none
theorem unique_neighbor_of_edge_color (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → C)
    (proper : ∀ a b : G.edgeSet, a ≠ b →
      (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b)
    (u v w : V) (a : C) (hv : G.Adj u v) (hw : G.Adj u w)
    (hev : edgeColorAt G e u v = some a) (hew : edgeColorAt G e u w = some a) :
    v = w := by
  have hvColor : e ⟨s(u, v), hv⟩ = a := by simpa [edgeColorAt, hv] using hev
  have hwColor : e ⟨s(u, w), hw⟩ = a := by simpa [edgeColorAt, hw] using hew
  by_contra hne
  have heNe : (⟨s(u, v), hv⟩ : G.edgeSet) ≠ ⟨s(u, w), hw⟩ :=
    fun he => hne (Sym2.congr_right.mp (congrArg Subtype.val he))
  exact proper _ _ heNe ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    (hvColor.trans hwColor.symm)
end MolloyReed.IndependentExtension
namespace IndependentFinishing.Sharpness
end IndependentFinishing.Sharpness
end
section
namespace MolloyReed.LocalPartition
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
private def Mono {m : ℕ} (f : V → Fin m) (e : Finset V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, f x = f y
private noncomputable def good (m : ℕ) (E : Finset (Finset V)) (s : Finset V) :
    Finset (V → Fin m) := by
  classical
  exact univ.filter (fun f => ∀ e ∈ E, e ⊆ s → ¬ Mono f e)
private lemma mem_good {m : ℕ} {E : Finset (Finset V)} {s : Finset V} {f : V → Fin m} :
    f ∈ good m E s ↔ ∀ e ∈ E, e ⊆ s → ¬ Mono f e := by
  classical
  simp [good]
private noncomputable def offenders (m : ℕ) (E : Finset (Finset V)) (s e : Finset V) :
    Finset (V → Fin m) := by
  classical
  exact (good m E s).filter (fun f => Mono f e)
private lemma count_offenders (m : ℕ) (E : Finset (Finset V)) (s e : Finset V)
    (v : V) (hv : v ∈ e) :
    (offenders m E s e).card * m ^ (e.erase v).card ≤ (good m E (s \ e.erase v)).card := by
  classical
  let t := e.erase v
  let recolor (p : (offenders m E s e) × (t → Fin m)) (x : V) : Fin m :=
    if h : x ∈ t then p.2 ⟨x, h⟩ else p.1.val x
  have hgood (p : (offenders m E s e) × (t → Fin m)) : recolor p ∈ good m E (s \ t) := by
    apply mem_good.mpr
    intro a ha has hm
    have h := mem_good.mp (Finset.mem_filter.mp p.1.property).1 a ha
      (fun x hx => (Finset.mem_sdiff.mp (has hx)).1)
    apply h
    intro x hx y hy
    simpa [recolor, (Finset.mem_sdiff.mp (has hx)).2, (Finset.mem_sdiff.mp (has hy)).2] using
      hm x hx y hy
  let inj (p : (offenders m E s e) × (t → Fin m)) : good m E (s \ t) := ⟨_, hgood p⟩
  have hinj : Function.Injective inj := by
    intro p q eq
    have same (x : V) : recolor p x = recolor q x := congrFun (congrArg Subtype.val eq) x
    have equal_v : p.1.val v = q.1.val v := by simpa [recolor, t] using same v
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ t
      · have he : x ∈ e := (Finset.mem_erase.mp hx).2
        exact ((Finset.mem_filter.mp p.1.property).2 x he v hv).trans
          (equal_v.trans ((Finset.mem_filter.mp q.1.property).2 x he v hv).symm)
      · simpa [recolor, hx] using same x
    · funext x
      simpa [recolor, x.property] using same x.val
  have size := Fintype.card_le_of_injective inj hinj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at size
  exact size
omit [Fintype V] in
private lemma release_many (g : Finset V → ℕ) {n : ℕ}
    (step : ∀ a : Finset V, a.card < n → ∀ u ∉ a, g a ≤ 2 * g (insert u a))
    (s t : Finset V) (hs : s.card ≤ n) : g (s \ t) ≤ 2 ^ t.card * g s := by
  induction t using Finset.induction_on generalizing s with
  | empty => simp
  | @insert x t hxt ih =>
    have hid : s \ insert x t = (s.erase x) \ t := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    have one : g (s.erase x) ≤ 2 * g s := by
      by_cases hx : x ∈ s
      · have := step (s.erase x) (lt_of_lt_of_le (card_erase_lt_of_mem hx) hs)
          x (notMem_erase x s)
        simpa [insert_erase hx] using this
      · rw [erase_eq_of_notMem hx]
        omega
    rw [hid, card_insert_of_notMem hxt, pow_succ]
    calc
      _ ≤ 2 ^ t.card * g (s.erase x) :=
        ih _ (le_trans (card_le_card (erase_subset _ _)) hs)
      _ ≤ 2 ^ t.card * (2 * g s) := Nat.mul_le_mul_left _ one
      _ = _ := by ac_rfl
private theorem avoid_uniform_edges (m r D : ℕ) (E : Finset (Finset V)) (hm : 0 < m)
    (size : ∀ e ∈ E, e.card = r + 1)
    (degree : ∀ v, (E.filter (fun e => v ∈ e)).card ≤ D)
    (budget : 2 * D * 2 ^ r ≤ m ^ r) :
    ∃ f : V → Fin m, ∀ e ∈ E, ¬ Mono f e := by
  classical
  let g (s : Finset V) := (good m E s).card
  have step (n : ℕ) : ∀ s : Finset V, s.card = n → ∀ v ∉ s, g s ≤ 2 * g (insert v s) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs v hv
      let F := E.filter (fun e => v ∈ e)
      have cover : good m E s ⊆ good m E (insert v s) ∪ F.biUnion (offenders m E s) := by
        intro f hf
        by_cases h : f ∈ good m E (insert v s)
        · exact mem_union_left _ h
        · rw [mem_good] at h
          push Not at h
          obtain ⟨e, he, hsub, hmono⟩ := h
          have hve : v ∈ e := by
            by_contra hvn
            apply mem_good.mp hf e he _ hmono
            intro x hx
            exact (mem_insert.mp (hsub hx)).resolve_left (fun h => hvn (h ▸ hx))
          exact mem_union_right _ (mem_biUnion.mpr
            ⟨e, mem_filter.mpr ⟨he,hve⟩, mem_filter.mpr ⟨hf,hmono⟩⟩)
      let b := ∑ e ∈ F, (offenders m E s e).card
      have hc : g s ≤ g (insert v s) + b :=
        (card_le_card cover).trans ((card_union_le ..).trans
          (Nat.add_le_add_left (card_biUnion_le ..) _))
      have hb : b * m ^ r ≤ D * 2 ^ r * g s := by
        calc
          b * m ^ r = ∑ e ∈ F, (offenders m E s e).card * m ^ r :=
            Finset.sum_mul ..
          _ ≤ ∑ _e ∈ F, 2 ^ r * g s := by
            apply sum_le_sum
            intro e he
            obtain ⟨heE, hve⟩ := mem_filter.mp he
            have herr : (e.erase v).card = r := by rw [card_erase_of_mem hve, size e heE]; omega
            have h₁ := count_offenders m E s e v hve
            have h₂ := release_many g (n := n) (fun a ha => ih _ ha a rfl)
              s (e.erase v) hs.le
            rw [herr] at h₁ h₂
            exact h₁.trans h₂
          _ = F.card * (2 ^ r * g s) := by simp
          _ ≤ D * (2 ^ r * g s) := Nat.mul_le_mul_right _ (degree v)
          _ = _ := by ac_rfl
      have cmp : (2 * b) * m ^ r ≤ g s * m ^ r := by
        calc
          _ = 2 * (b * m ^ r) := by ac_rfl
          _ ≤ 2 * (D * 2 ^ r * g s) := Nat.mul_le_mul_left _ hb
          _ = (2 * D * 2 ^ r) * g s := by ac_rfl
          _ ≤ m ^ r * g s := Nat.mul_le_mul_right _ budget
          _ = _ := Nat.mul_comm ..
      have hb' : 2 * b ≤ g s := by
        by_contra hn
        exact (not_lt_of_ge cmp) (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) (Nat.pow_pos hm))
      omega
  have positive (s : Finset V) : 0 < g s := by
    induction s using Finset.induction_on with
    | empty =>
      apply Finset.card_pos.mpr
      refine ⟨fun _ => ⟨0, hm⟩, mem_good.mpr ?_⟩
      intro e he sub
      have hz := card_le_card sub
      rw [size e he, card_empty] at hz
      omega
    | @insert v s hv ih =>
      have hh := step s.card s rfl v hv
      omega
  obtain ⟨f, hf⟩ := card_pos.mp (positive univ)
  exact ⟨f, fun e he => mem_good.mp hf e he (subset_univ _)⟩
theorem exists_neighborhood_partition {q : ℕ} (hq : 0 < q)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : q ≤ d)
    (deg : ∀ v, G.degree v ≤ d) :
    ∃ layer : V → Fin (2 ^ (8*q+8)), ∀ v i,
      ((G.neighborFinset v).filter (fun u => layer u = i)).card ≤ d / q := by
  classical
  let r := d / q
  let E := univ.biUnion (fun v => (G.neighborFinset v).powersetCard (r+1))
  have size (e : Finset V) (he : e ∈ E) : e.card = r+1 := by
    obtain ⟨v, _, h⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp h).2
  have incidence (v : V) : (E.filter (fun e => v ∈ e)).card ≤ d * 2 ^ d := by
    let localSets := (G.neighborFinset v).biUnion (fun w => (G.neighborFinset w).powerset)
    have hs : (E.filter (fun e => v ∈ e)) ⊆ localSets := by
      intro e he
      obtain ⟨heE,hv⟩ := mem_filter.mp he
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp heE
      have hsub := (mem_powersetCard.mp hw).1
      have hvw := (G.mem_neighborFinset w v).mp (hsub hv)
      exact mem_biUnion.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw.symm, mem_powerset.mpr hsub⟩
    calc
      _ ≤ localSets.card := card_le_card hs
      _ ≤ ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).powerset.card := card_biUnion_le ..
      _ ≤ ∑ _w ∈ G.neighborFinset v, 2 ^ d := by
        apply sum_le_sum
        intro w _
        rw [card_powerset, G.card_neighborFinset_eq_degree]
        exact Nat.pow_le_pow_right (by decide) (deg w)
      _ = G.degree v * 2 ^ d := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (deg v)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hd)
  have hqr : q ≤ q*r := by simpa using Nat.mul_le_mul_left q hr
  have hexp : 1+d+d+r ≤ (8*q+8)*r := by
    have part : q*r+d%q=d := Nat.div_add_mod d q
    have rem := Nat.mod_lt d hq
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have lt_pow_two (a : ℕ) : a < 2 ^ a := by
    induction a with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have budget : 2 * (d * 2 ^ d) * 2 ^ r ≤ (2 ^ (8*q+8)) ^ r := by
    calc
      _ ≤ 2 * (2 ^ d * 2 ^ d) * 2 ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lt_pow_two d).le))
      _ = 2 ^ (1+d+d+r) := by simp [pow_add, Nat.mul_assoc]
      _ ≤ 2 ^ ((8*q+8)*r) := Nat.pow_le_pow_right (by decide) hexp
      _ = _ := pow_mul ..
  obtain ⟨layer, h⟩ := avoid_uniform_edges (2^(8*q+8)) r (d*2^d) E
    (Nat.pow_pos (by decide)) size incidence budget
  refine ⟨layer, ?_⟩
  intro v i
  by_contra hn
  let P := (G.neighborFinset v).filter (fun u => layer u = i)
  have hP : r + 1 ≤ P.card := Nat.succ_le_of_lt (lt_of_not_ge hn)
  obtain ⟨e, heP, heSize⟩ := Finset.exists_subset_card_eq hP
  have subsetN : e ⊆ G.neighborFinset v := fun x hx => (mem_filter.mp (heP hx)).1
  apply h e (mem_biUnion.mpr ⟨v, mem_univ _, mem_powersetCard.mpr ⟨subsetN,heSize⟩⟩)
  intro x hx y hy
  exact (mem_filter.mp (heP hx)).2.trans (mem_filter.mp (heP hy)).2.symm
end MolloyReed.LocalPartition
end
section
namespace MolloyReed.SparseBatches
open MolloyReed.IndependentExtension
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
def Extends (p old : V → Option C) : Prop :=
  ∀ v a, old v = some a → p v = some a
def ProperPartial (G : SimpleGraph V) (p : V → Option C) : Prop :=
  ∀ u v a, G.Adj u v → p u = some a → p v ≠ some a
def available (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Option C) (u : V) :
    Finset C :=
  Finset.univ.filter (fun a => ∀ v, G.Adj u v → p v ≠ some a)
def incoming (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (p : V → Option C) (t : V) : Finset V :=
  (G.neighborFinset t).filter (fun u => p u = edgeColorAt G e t u)
def SparseChoice (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C) (r : ℕ) : Prop :=
  ∀ (A : Finset V) (L : V → Finset C),
    (∀ u ∈ A, 8 * r ≤ (L u).card) →
    (∀ t, (A.filter (G.Adj t)).card ≤ r) →
    ∃ f : V → C, (∀ u ∈ A, f u ∈ L u) ∧
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v) ∧
      ∀ t, (A.filter (fun u => G.Adj t u ∧ some (f u) = edgeColorAt G e t u)).card ≤ 1
theorem finish_from_persistent_reserve
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (m r : ℕ) (layer : V → Fin m) (old : V → Option C)
    (oldProper : ProperPartial G old)
    (reserve : ∀ p : V → Option C, Extends p old → ∀ u, p u = none →
      8 * r ≤ (available G p u).card)
    (cap : ∀ t i, ((G.neighborFinset t).filter (fun u => layer u = i)).card ≤ r)
    (choose : SparseChoice G e r) :
    ∃ f : V → C, Extends (fun v => some (f v)) old ∧
      (∀ u v, G.Adj u v → f u ≠ f v) ∧
      ∀ t, (incoming G e (fun v => some (f v)) t).card ≤ (incoming G e old t).card + m := by
  classical
  let Good (n : ℕ) (p : V → Option C) : Prop :=
    Extends p old ∧ ProperPartial G p ∧
    (∀ u, p u = none ↔ old u = none ∧ n ≤ (layer u).val) ∧
    ∀ t, (incoming G e p t).card ≤ (incoming G e old t).card + n
  have build (n : ℕ) : ∃ p, Good n p := by
    induction n with
    | zero =>
      refine ⟨old, fun _ _ h => h, oldProper, ?_, ?_⟩
      · intro u
        simp
      · intro t
        simp
    | succ n ih =>
      obtain ⟨p, keep, proper, emptyAt, bound⟩ := ih
      let A := Finset.univ.filter (fun u => old u = none ∧ (layer u).val = n)
      have active {u} : u ∈ A ↔ old u = none ∧ (layer u).val = n := by simp [A]
      have freshLists (u) (hu : u ∈ A) : 8 * r ≤ (available G p u).card :=
        reserve p keep u ((emptyAt u).mpr ⟨(active.mp hu).1, (active.mp hu).2.ge⟩)
      have sparse (t : V) : (A.filter (G.Adj t)).card ≤ r := by
        by_cases hn : n < m
        · apply le_trans (Finset.card_le_card ?_) (cap t ⟨n, hn⟩)
          intro u hu
          obtain ⟨hA, hAdj⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset t u).mpr hAdj,
            Fin.ext (active.mp hA).2⟩
        · have hempty : A = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro u hu
            exact hn ((active.mp hu).2 ▸ (layer u).isLt)
          simp [hempty]
      obtain ⟨newColor, listed, sameBatch, one⟩ := choose A (available G p) freshLists sparse
      let next (u : V) := if u ∈ A then some (newColor u) else p u
      have againstOld (u) (hu : u ∈ A) (v) (huv : G.Adj u v) : p v ≠ some (newColor u) :=
        (Finset.mem_filter.mp (listed u hu)).2 v huv
      refine ⟨next, ?_, ?_, ?_, ?_⟩
      · intro u a hu
        have hA : u ∉ A := fun h => by simpa [hu] using (active.mp h).1
        simpa [next, hA] using keep u a hu
      · intro u v a huv hua hva
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · exact sameBatch u hu v hv huv
            ((Option.some.inj (by simpa [next, hu] using hua)).trans
              (Option.some.inj (by simpa [next, hv] using hva)).symm)
        · have ha : newColor u = a := by simpa [next, hu] using hua
          exact againstOld u hu v huv (by simpa [next, hv, ha] using hva)
        · have ha : newColor v = a := by simpa [next, hv] using hva
          exact againstOld v hv u (G.adj_symm huv) (by simpa [next, hu, ha] using hua)
        · exact proper u v a huv (by simpa [next, hu] using hua) (by simpa [next, hv] using hva)
      · intro u
        by_cases hu : u ∈ A
        · have hlev := (active.mp hu).2
          simp [next, hu, hlev]
        · rw [show next u = p u by simp [next, hu], emptyAt]
          have hdiff : old u = none → (layer u).val ≠ n := fun h heq => hu (active.mpr ⟨h, heq⟩)
          constructor <;> rintro ⟨h, hh⟩ <;> exact ⟨h, by have := hdiff h; omega⟩
      · intro t
        let changed := A.filter (fun u => G.Adj t u ∧ some (newColor u) = edgeColorAt G e t u)
        have sub : incoming G e next t ⊆ incoming G e p t ∪ changed := by
          intro u hu
          obtain ⟨hAdj, heq⟩ := Finset.mem_filter.mp hu
          by_cases hA : u ∈ A
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨hA, (G.mem_neighborFinset t u).mp hAdj, by simpa [next, hA] using heq⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
              ⟨hAdj, by simpa [next, hA] using heq⟩))
        have hadd := (Finset.card_le_card sub).trans
          (Finset.card_union_le (incoming G e p t) changed)
        have hone : changed.card ≤ 1 := one t
        have hprev := bound t
        omega
  obtain ⟨p, keep, proper, emptyAt, bound⟩ := build m
  have full (u : V) : ∃ a : C, p u = some a := by
    cases h : p u with
    | none => exact ((Nat.not_le_of_lt (layer u).isLt) ((emptyAt u).mp h).2).elim
    | some a => exact ⟨a, rfl⟩
  choose f hf using full
  have same : (fun v => some (f v)) = p := funext (fun v => (hf v).symm)
  refine ⟨f, same ▸ keep, ?_, ?_⟩
  · intro u v huv heq
    exact proper u v (f u) huv (hf u) (heq ▸ hf v)
  · simpa only [same] using bound
omit [Fintype C] in
theorem rejects_le_incoming_succ
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b) (f : V → C) (t : V) :
    {a : Sym2 V | t ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, f v = e ⟨a, ha⟩}.ncard ≤
      (incoming G e (fun v => some (f v)) t).card + 1 := by
  classical
  let fromSelf : Set (Sym2 V) := {a | t ∈ a ∧ ∃ ha : a ∈ G.edgeSet, f t = e ⟨a,ha⟩}
  let fromNeighbors := (fun v => s(t,v)) '' (incoming G e (fun v => some (f v)) t : Set V)
  have selfBound : fromSelf.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff).mpr
    rintro a b ⟨hat, hae, hca⟩ ⟨hbt, hbe, hcb⟩
    by_contra hn
    exact he ⟨a,hae⟩ ⟨b,hbe⟩ (fun h => hn (congrArg Subtype.val h))
      ⟨t,hat,hbt⟩ (hca.symm.trans hcb)
  have restBound : fromNeighbors.ncard = (incoming G e (fun v => some (f v)) t).card :=
    (Set.ncard_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)).trans
      (Set.ncard_coe_finset _)
  have sub : {a : Sym2 V | t ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, f v = e ⟨a,ha⟩} ⊆
      fromNeighbors ∪ fromSelf := by
    rintro a ⟨ht, heA, v, hv, hc⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ht
    rcases Sym2.mem_iff.mp hv with h | h
    · subst v
      exact Or.inr ⟨ht,heA,hc⟩
    · subst v
      have hadj := G.mem_edgeSet.mp heA
      exact Or.inl ⟨w, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset t w).mpr hadj, by simp [edgeColorAt, hadj, hc]⟩, rfl⟩
  exact (Set.ncard_le_ncard sub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add restBound.le selfBound))
end MolloyReed.SparseBatches
end
section
namespace MolloyReed.SafePairRound
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
def Safe (f : V → Fin k) (v : V) : Prop :=
  (∀ w, G.Adj v w → f w ≠ f v) ∧
  ∀ t, G.Adj v t → label v t = f v → ∀ w, G.Adj w t → label w t = f w → w = v
noncomputable def clean (f : V → Fin k) (v : V) : Option (Fin k) := by
  classical
  exact if Safe G label f v then some (f v) else none
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clean_eq_some {f : V → Fin k} {v a} :
    clean G label f v = some a ↔ Safe G label f v ∧ f v = a := by
  classical
  by_cases h : Safe G label f v <;> simp [clean,h]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clean_proper (f : V → Fin k) {u v a b}
    (h : G.Adj u v) (hu : clean G label f u = some a) (hv : clean G label f v = some b) :
    a ≠ b := by
  obtain ⟨hs,rfl⟩ := (clean_eq_some G label).mp hu
  obtain ⟨_,rfl⟩ := (clean_eq_some G label).mp hv
  exact (hs.1 _ h).symm
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clean_unique_incoming (f : V → Fin k) {t u v}
    (hu : G.Adj u t) (hv : G.Adj v t)
    (cu : clean G label f u = some (label u t))
    (cv : clean G label f v = some (label v t)) : u = v := by
  obtain ⟨hs,he⟩ := (clean_eq_some G label).mp cv
  exact hs.2 _ hv he.symm _ hu ((clean_eq_some G label).mp cu).2.symm
private def targets (x : V) (a : Fin k) : Finset V :=
  (G.neighborFinset x).filter (fun t => label x t = a)
omit [DecidableEq V] in
private lemma targets_small
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (x : V) (a : Fin k) : (targets G label x a).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht w hw
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨hw,hd⟩ := mem_filter.mp hw
  exact proper _ _ _ ((G.mem_neighborFinset ..).mp ht) ((G.mem_neighborFinset ..).mp hw)
    (hc.trans hd.symm)
private lemma power_loss (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    k ^ (n+1) ≤ (k-3) ^ (n+1) + ((n+1)*3) * k^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have split : k-3+3=k := by omega
    calc
      k ^ (n+1+1) = k^(n+1)*(k-3) + k^(n+1)*3 := by rw [← Nat.mul_add,split,pow_succ]
      _ ≤ ((k-3)^(n+1) + (n+1)*3*k^n)*(k-3) + k^(n+1)*3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = (k-3)^(n+1+1) + (n+1)*3*k^n*(k-3) + k^(n+1)*3 := by simp only [Nat.add_mul,pow_succ]
      _ ≤ (k-3)^(n+1+1) + (n+1)*3*k^n*k + k^(n+1)*3 := by
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _) _
      _ = _ := by simp only [pow_succ]; ring
private lemma small_power (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hs : 6*n ≤ k) :
    k^n ≤ 2*(k-3)^n := by
  cases n with
  | zero => simp
  | succ n =>
    have loss := power_loss k hk n
    have half : 2*((n+1)*3*k^n) ≤ k^(n+1) := by
      calc
        _ = k^n*(6*(n+1)) := by ring
        _ ≤ k^n*k := Nat.mul_le_mul_left _ hs
        _ = _ := (pow_succ ..).symm
    omega
private lemma grouped_power (k : ℕ) (hk : 3 ≤ k) (s : ℕ) (hs : 6*s ≤ k)
    (g n : ℕ) (hn : n ≤ g*s) : k^n ≤ 2^g*(k-3)^n := by
  induction g generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    simp [this]
  | succ g ih =>
    let b := min n s
    have hn' : n-b ≤ g*s := by rw [Nat.succ_mul] at hn; dsimp [b]; omega
    have add : b+(n-b)=n := by dsimp [b]; omega
    have split (a : ℕ) : a^b*a^(n-b)=a^n := by rw [←pow_add,add]
    calc
      k^n = k^b*k^(n-b) := (split k).symm
      _ ≤ (2*(k-3)^b) * (2^g*(k-3)^(n-b)) :=
        Nat.mul_le_mul (small_power k hk b ((Nat.mul_le_mul_left _ (min_le_right ..)).trans hs))
          (ih (n-b) hn')
      _ = (2^g*2)*((k-3)^b*(k-3)^(n-b)) := by ac_rfl
      _ = _ := by rw [split, pow_succ]
private theorem count_rectangular_event (hk : 12 ≤ k) {x y : V} (hne : x ≠ y) (a : Fin k)
    (S : Finset V) (hs : S.card ≤ 5*k) (ban : V → Finset (Fin k))
    (hb : ∀ z, (ban z).card ≤ 3) (events : Finset (V → Fin k))
    (sufficient : ∀ f : V → Fin k, f x = a → f y = a →
      (∀ z ∈ S, z ≠ x → z ≠ y → f z ∉ ban z) → f ∈ events) :
    k ^ Fintype.card V ≤ 2^60 * k^2 * events.card := by
  classical
  let pins : Finset V := {x,y}
  let near := S \ pins
  let rest := univ \ (pins ∪ near)
  let opts (z : V) : Finset (Fin k) := if z ∈ pins then {a} else if z ∈ near then
    univ \ ban z else univ
  have pin (z : V) (hz : z ∈ pins) : (opts z).card = 1 := by simp [opts,hz]
  have enough (z : V) (hz : z ∈ near) : k-3 ≤ (opts z).card := by
    obtain ⟨_,hn⟩ := mem_sdiff.mp hz
    have h := Finset.le_card_sdiff (ban z) (univ : Finset (Fin k))
    have bh := hb z
    simp [opts,hn,hz] at *
    omega
  have free (z : V) (hz : z ∈ rest) : (opts z).card = k := by
    have h := (mem_sdiff.mp hz).2
    simp only [mem_union,not_or] at h
    simp [opts,h.1,h.2]
  have hx : x ∈ pins := by simp [pins]
  have hy : y ∈ pins := by simp [pins]
  let build (g : (z : V) → opts z) (z : V) : Fin k := (g z).val
  have ok (g : (z : V) → opts z) : build g ∈ events := by
    apply sufficient
    · simpa [build,opts,hx] using (g x).property
    · simpa [build,opts,hy] using (g y).property
    · intro z hz hzx hzy
      have hnp : z ∉ pins := by simp [pins,hzx,hzy]
      have hn : z ∈ near := mem_sdiff.mpr ⟨hz,hnp⟩
      have h := (g z).property
      simpa [build,opts,hnp,hn] using h
  let injection (g : (z : V) → opts z) : events := ⟨_, ok g⟩
  have inj : Function.Injective injection := by
    intro p q eq
    funext z
    exact Subtype.ext (congrFun (congrArg Subtype.val eq) z)
  have cards : (∏ z, (opts z).card) ≤ events.card := by
    simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_le_of_injective injection inj
  have dp : Disjoint pins near := disjoint_left.mpr
    (fun z hz h => (mem_sdiff.mp h).2 hz)
  have dr : Disjoint (pins∪near) rest := disjoint_left.mpr
    (fun z hz h => (mem_sdiff.mp h).2 hz)
  have allU : (pins ∪ near) ∪ rest = univ := by ext z; simp [rest]
  have count : (k-3)^near.card*k^rest.card ≤ events.card := by
    apply le_trans _ cards
    rw [← allU,prod_union dr,prod_union dp]
    have HP : (∏ z ∈ pins, (opts z).card) = 1 := prod_eq_one pin
    have HN : (k-3)^near.card ≤ ∏ z ∈ near, (opts z).card := by
      simpa using (Finset.prod_le_prod' (s := near) enough)
    have HR : (∏ z ∈ rest, (opts z).card) = k^rest.card := by
      calc _ = ∏ _z ∈ rest, k := prod_congr rfl free
           _ = _ := by simp
    rw [HP,HR,one_mul]
    exact Nat.mul_le_mul_right _ HN
  have pinCard : pins.card = 2 := by simp [pins,hne]
  have ncard : Fintype.card V = 2+near.card+rest.card := by
    have hcard := congrArg Finset.card allU
    rw [card_union_of_disjoint dr,card_union_of_disjoint dp,pinCard,card_univ] at hcard
    exact hcard.symm
  have nbound : near.card ≤ 60*(k/6) := by
    have nearLe := (card_le_card (sdiff_subset (s := S) (t := pins))).trans hs
    change (S \ pins).card ≤ _
    omega
  have grow := grouped_power k (by omega) (k/6) (by omega) 60 near.card nbound
  calc
    _ = k^2 * k^near.card * k^rest.card := by rw [ncard,pow_add,pow_add]
    _ ≤ k^2 * (2^60 * (k-3)^near.card) * k^rest.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ grow)
    _ = (2^60 * k^2) * ((k-3)^near.card*k^rest.card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ count
noncomputable def pairEvent (v x y : V) (a : Fin k) : Finset (V → Fin k) := by
  classical
  exact univ.filter (fun f => clean G label f x = some a ∧ clean G label f y = some a ∧
    ∀ z, G.Adj v z → f z = a → z = x ∨ z = y)
theorem safe_pair_probability (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v x y : V) (a : Fin k) (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    k ^ Fintype.card V ≤ 2^60 * k^2 * (pairEvent G label v x y a).card := by
  classical
  let T := targets G label x a ∪ targets G label y a
  let S := (G.neighborFinset v ∪ G.neighborFinset x ∪ G.neighborFinset y) ∪
    T.biUnion (fun t => G.neighborFinset t)
  let ban (z : V) := insert a (T.image (label z))
  have tsmall : T.card ≤ 2 := (card_union_le ..).trans
    (Nat.add_le_add (targets_small G label proper x a) (targets_small G label proper y a))
  have nth (z : V) : (G.neighborFinset z).card ≤ k := by simpa using deg z
  have localBound : S.card ≤ 5*k := by
    have h₁ := card_union_le (G.neighborFinset v) (G.neighborFinset x)
    have h₂ := card_union_le (G.neighborFinset v ∪ G.neighborFinset x) (G.neighborFinset y)
    have hb : (T.biUnion (fun t => G.neighborFinset t)).card ≤ 2*k := by
      calc
        _ ≤ ∑ t ∈ T, (G.neighborFinset t).card := card_biUnion_le ..
        _ ≤ ∑ _t ∈ T, k := sum_le_sum (fun t _ => nth t)
        _ = T.card*k := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ tsmall
    have bound := card_union_le (G.neighborFinset v ∪ G.neighborFinset x ∪ G.neighborFinset y)
      (T.biUnion (fun t => G.neighborFinset t))
    dsimp [S]
    have := nth x
    have := nth y
    have := nth v
    omega
  have few (z : V) : (ban z).card ≤ 3 := by
    have hi := card_insert_le a (T.image (label z))
    have hj := card_image_le (s := T) (f := label z)
    dsimp [ban]
    omega
  apply count_rectangular_event hk hne a S localBound ban few
  intro f fx fy restricted
  have fp (u : V) (hp : u = x ∨ u = y) : f u = a := by rcases hp with rfl | rfl <;> assumption
  have independent (u z : V) (hu : u=x ∨ u=y) (hz : z=x ∨ z=y) : ¬ G.Adj u z := by
    rcases hu with rfl|rfl <;> rcases hz with rfl|rfl
    · exact fun h => G.irrefl h
    · exact hnadj
    · exact fun h => hnadj h.symm
    · exact fun h => G.irrefl h
  have safe (u : V) (hu : u=x ∨ u=y) : Safe G label f u := by
    refine ⟨?_,?_⟩
    · intro w hw heq
      have hwp : ¬(w=x ∨ w=y) := fun hp => independent u w hu hp hw
      have memS : w ∈ S := by
        apply mem_union_left
        rcases hu with rfl|rfl
        · exact mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset ..).mpr hw))
        · exact mem_union_right _ ((G.mem_neighborFinset ..).mpr hw)
      have no := restricted w memS (fun h => hwp (Or.inl h)) (fun h => hwp (Or.inr h))
      exact no ((heq.trans (fp u hu)).symm ▸ (mem_insert_self ..))
    · intro t hut hlabel w hwt hwlabel
      have ta : label u t = a := hlabel.trans (fp u hu)
      have ht : t ∈ T := by
        rcases hu with rfl|rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hut,ta⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hut,ta⟩)
      by_cases hw : w=x ∨ w=y
      · exact proper t w u hwt.symm hut.symm
          ((symm w t hwt).symm.trans (hwlabel.trans ((fp w hw).trans (ta.symm.trans (symm u t hut)))))
      · have memS : w ∈ S := mem_union_right _ (mem_biUnion.mpr
            ⟨t,ht,(G.mem_neighborFinset ..).mpr hwt.symm⟩)
        have no := restricted w memS (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h))
        exact (no (mem_insert_of_mem (mem_image.mpr ⟨t,ht,hwlabel⟩))).elim
  apply mem_filter.mpr
  refine ⟨mem_univ _,(clean_eq_some G label).mpr ⟨safe x (Or.inl rfl),fx⟩,
    (clean_eq_some G label).mpr ⟨safe y (Or.inr rfl),fy⟩,?_⟩
  intro z hz hza
  by_contra hn
  have memS : z ∈ S := mem_union_left _ (mem_union_left _ (mem_union_left _
    ((G.mem_neighborFinset ..).mpr hz)))
  exact restricted z memS (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
    (hza.symm ▸ mem_insert_self ..)
end MolloyReed.SafePairRound
end
section
namespace MolloyReed.SafePairRound
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
noncomputable def nonedges (v : V) : Finset (Finset V) := by
  classical
  exact ((G.neighborFinset v).powersetCard 2).filter
    (fun p => ∀ x ∈ p, ∀ y ∈ p, ¬ G.Adj x y)
end MolloyReed.SafePairRound
end
section
namespace MolloyReed.SafeWitness
open Finset
private lemma rotate_ne {n : ℕ} (h : 2 ≤ n) (x : Fin n) : finRotate n x ≠ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  intro eq
  have val := congrArg Fin.val eq
  rw [coe_finRotate] at val
  split at val
  · rename_i last
    subst x
    simp at val
    omega
  · omega
theorem receiver_buddies {V T : Type*} [DecidableEq V] (S : T → Finset V)
    (uniqueReceiver : ∀ {x t t'}, x ∈ S t → x ∈ S t' → t = t') :
    ∃ B : T → V → V,
      (∀ t x, x ∈ S t → B t x ∈ S t) ∧
      (∀ t x, 2 ≤ (S t).card → x ∈ S t → B t x ≠ x) ∧
      ∀ t x t' x', x ∈ S t → x' ∈ S t' → B t x = B t' x' → x = x' := by
  classical
  let e (t : T) := Fintype.equivFin (S t)
  let perm (t : T) : Equiv.Perm (S t) :=
    ((e t).trans (finRotate _)).trans (e t).symm
  let B (t : T) (x : V) := if h : x ∈ S t then (perm t ⟨x, h⟩).val else x
  have eqB (t : T) (x : V) (h : x ∈ S t) : B t x = (perm t ⟨x, h⟩).val := dif_pos h
  have member (t x) (h : x ∈ S t) : B t x ∈ S t := eqB t x h ▸ (perm t ⟨x, h⟩).property
  refine ⟨B, member, ?_, ?_⟩
  · intro t x count hx same
    have fixed : perm t ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((eqB t x hx).symm.trans same)
    have hh := congrArg (e t) fixed
    simp only [perm, Equiv.trans_apply, Equiv.apply_symm_apply] at hh
    exact rotate_ne (by simpa using count) _ hh
  · intro t x t' x' hx hx' same
    have tt := uniqueReceiver (member t x hx) (same.symm ▸ member t' x' hx')
    subst t'
    have h := (perm t).injective (Subtype.ext
      (((eqB t x hx).symm.trans same).trans (eqB t x' hx')))
    exact congrArg Subtype.val h
theorem pack_witness {V I C : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq C]
    (score : (V → C) → Finset I) (f : V → C) (cert : (a : score f) → Finset V)
    (s b : ℕ) (size : ∀ a, (cert a).card ≤ s)
    (overlap : ∀ x, (univ.filter (fun a => x ∈ cert a)).card ≤ b)
    (keeps : ∀ a g, (∀ x ∈ cert a, f x = g x) → a.val ∈ score g) :
    ∃ J : Finset V, J.card ≤ (score f).card * s ∧
      ∀ g, (score f).card ≤ (score g).card + b * (J.filter (fun x => f x ≠ g x)).card := by
  classical
  let J := univ.biUnion cert
  have small : J.card ≤ (score f).card * s := by
    simpa [J] using Finset.card_biUnion_le_card_mul univ cert s (fun a _ => size a)
  refine ⟨J, small, ?_⟩
  intro g
  let lost := univ.filter (fun a : score f => a.val ∉ score g)
  let D := J.filter (fun x => f x ≠ g x)
  have count : lost.card * 1 ≤ D.card * b := by
    apply Finset.card_mul_le_card_mul (fun a x => x ∈ cert a)
    · intro a ha
      by_contra! h
      have no : D.bipartiteAbove (fun a x => x ∈ cert a) a = ∅ := by
        apply Finset.card_eq_zero.mp
        omega
      apply (mem_filter.mp ha).2
      apply keeps a g
      intro x hx
      by_contra ne
      have hj : x ∈ J := mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
      have hd : x ∈ D := mem_filter.mpr ⟨hj, ne⟩
      have hbad : x ∈ D.bipartiteAbove (fun a x => x ∈ cert a) a := mem_filter.mpr ⟨hd, hx⟩
      simp [no] at hbad
    · intro x _
      refine le_trans (Finset.card_le_card ?_) (overlap x)
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  have remain : ((univ : Finset (score f)) \ lost).card ≤ (score g).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro a ha
      by_contra bad
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _, bad⟩)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ lost)
  simp only [Finset.card_univ, Fintype.card_coe] at partition
  rw [Nat.mul_comm b]
  change (score f).card ≤ (score g).card + D.card * b
  omega
open SafePairRound
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
end MolloyReed.SafeWitness
end
section
open scoped BigOperators
open Finset
namespace Work.Deep.Conc
noncomputable def expect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Set Ω) : ℝ :=
  expect (E.indicator fun _ => (1 : ℝ))
variable {Ω : Type*} [Fintype Ω]
lemma indicator_one_nonneg (E : Set Ω) (ω : Ω) : 0 ≤ E.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]
lemma indicator_one_le_one (E : Set Ω) (ω : Ω) : E.indicator (fun _ => (1 : ℝ)) ω ≤ 1 := by
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; norm_num
lemma prob_eq_sum (E : Set Ω) :
    prob E = (∑ ω, E.indicator (fun _ => (1 : ℝ)) ω) / (Fintype.card Ω : ℝ) := rfl
lemma expect_const' (c : ℝ) (h : 0 < Fintype.card Ω) :
    expect (fun _ : Ω => c) = c := by
  rw [expect, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
  exact mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h))
lemma expect_const [Nonempty Ω] (c : ℝ) : expect (fun _ : Ω => c) = c :=
  expect_const' c Fintype.card_pos
lemma expect_add (f g : Ω → ℝ) : expect (f + g) = expect f + expect g := by
  simp only [expect, Pi.add_apply, Finset.sum_add_distrib, add_div]
lemma expect_sub (f g : Ω → ℝ) : expect (f - g) = expect f - expect g := by
  simp only [expect, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
lemma expect_const_mul (f : Ω → ℝ) (c : ℝ) : expect (fun ω => c * f ω) = c * expect f := by
  rw [expect, expect, ← Finset.mul_sum, ← mul_div_assoc]
lemma expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect (f i) := by
  simp only [expect, Finset.sum_div]
  rw [Finset.sum_comm]
lemma expect_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ expect f := by
  have hc : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  rw [expect]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) hc
lemma expect_mono {f g : Ω → ℝ} (h : f ≤ g) : expect f ≤ expect g := by
  have hc : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  rw [expect, expect]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) hc
lemma expect_mono' {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : expect f ≤ expect g :=
  expect_mono h
lemma expect_le_of_forall_le {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c)
    (hc : 0 < Fintype.card Ω) : expect f ≤ c := by
  have := expect_mono (f := f) (g := fun _ => c) h
  rwa [expect_const' c hc] at this
lemma prob_nonneg (E : Set Ω) : 0 ≤ prob E :=
  expect_nonneg fun _ => indicator_one_nonneg E _
lemma prob_le_one (E : Set Ω) (hc : 0 < Fintype.card Ω) : prob E ≤ 1 :=
  expect_le_of_forall_le (f := E.indicator fun _ => (1:ℝ))
    (fun ω => indicator_one_le_one E ω) hc
lemma prob_mono {A B : Set Ω} (h : A ⊆ B) : prob A ≤ prob B := by
  refine expect_mono' fun ω => ?_
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h hA)]
  · rw [Set.indicator_of_notMem hA]
    exact indicator_one_nonneg B ω
lemma prob_empty : prob (∅ : Set Ω) = 0 := by
  simp [prob, expect]
lemma prob_univ [Nonempty Ω] : prob (Set.univ : Set Ω) = 1 := by
  have h1 : (Set.univ : Set Ω).indicator (fun _ => (1:ℝ)) = fun _ => (1:ℝ) := by
    funext ω
    exact Set.indicator_of_mem (Set.mem_univ ω) _
  rw [prob, h1, expect_const]
lemma prob_compl [Nonempty Ω] (E : Set Ω) : prob Eᶜ = 1 - prob E := by
  have hpt : (Eᶜ).indicator (fun _ => (1:ℝ))
      = (fun _ : Ω => (1:ℝ)) - E.indicator (fun _ => (1:ℝ)) := by
    funext ω
    rw [Pi.sub_apply]
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h)]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h)]; ring
  rw [prob, prob, hpt, expect_sub, expect_const]
lemma prob_union_le (A B : Set Ω) : prob (A ∪ B) ≤ prob A + prob B := by
  have hpt : (A ∪ B).indicator (fun _ => (1:ℝ))
      ≤ A.indicator (fun _ => (1:ℝ)) + B.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hA : ω ∈ A
    · have h1 : (A ∪ B).indicator (fun _ => (1:ℝ)) ω = 1 :=
        Set.indicator_of_mem (s := A ∪ B) (Or.inl hA) _
      have h2 : A.indicator (fun _ => (1:ℝ)) ω = 1 := Set.indicator_of_mem hA _
      rw [Pi.add_apply, h1, h2]
      linarith [indicator_one_nonneg B ω]
    · by_cases hB : ω ∈ B
      · have h1 : (A ∪ B).indicator (fun _ => (1:ℝ)) ω = 1 :=
          Set.indicator_of_mem (s := A ∪ B) (Or.inr hB) _
        have h2 : B.indicator (fun _ => (1:ℝ)) ω = 1 := Set.indicator_of_mem hB _
        have h3 : A.indicator (fun _ => (1:ℝ)) ω = 0 := Set.indicator_of_notMem hA _
        rw [Pi.add_apply, h1, h2, h3]; norm_num
      · have h1 : (A ∪ B).indicator (fun _ => (1:ℝ)) ω = 0 :=
          Set.indicator_of_notMem (s := A ∪ B) (by simp [hA, hB]) _
        have h3 : A.indicator (fun _ => (1:ℝ)) ω = 0 := Set.indicator_of_notMem hA _
        rw [Pi.add_apply, h1, h3]
        linarith [indicator_one_nonneg B ω]
  have h := expect_mono hpt
  rw [expect_add] at h
  rwa [← prob, ← prob, ← prob] at h
end Work.Deep.Conc
end
section
open scoped BigOperators
namespace Work.Deep.Reed
structure FinProb (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  wt_nonneg : ∀ ω, 0 ≤ wt ω
  wt_sum : ∑ ω, wt ω = 1
namespace FinProb
variable {Ω : Type*} [Fintype Ω]
noncomputable def prob (μ : FinProb Ω) (A : Set Ω) : ℝ := by
  classical
  exact ∑ ω, if ω ∈ A then μ.wt ω else 0
lemma prob_nonneg (μ : FinProb Ω) (A : Set Ω) : 0 ≤ μ.prob A := by
  classical
  rw [prob]
  refine Finset.sum_nonneg fun ω _ => ?_
  by_cases h : ω ∈ A
  · simp [h, μ.wt_nonneg ω]
  · simp [h]
lemma prob_mono (μ : FinProb Ω) {A B : Set Ω} (h : A ⊆ B) : μ.prob A ≤ μ.prob B := by
  classical
  rw [prob, prob]
  exact Finset.sum_le_sum fun ω _ => by
    by_cases hA : ω ∈ A
    · simp [hA, h hA]
    · by_cases hB : ω ∈ B
      · simp [hA, hB, μ.wt_nonneg ω]
      · simp [hA, hB]
lemma prob_univ (μ : FinProb Ω) : μ.prob Set.univ = 1 := by
  classical
  rw [prob]
  simp [μ.wt_sum]
lemma prob_le_one (μ : FinProb Ω) (A : Set Ω) : μ.prob A ≤ 1 := by
  have h := prob_mono μ (Set.subset_univ A)
  rwa [prob_univ] at h
lemma prob_empty (μ : FinProb Ω) : μ.prob ∅ = 0 := by
  classical
  rw [prob]; simp
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinProb Ω where
  wt := fun _ => (Fintype.card Ω : ℝ)⁻¹
  wt_nonneg := fun _ => by positivity
  wt_sum := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
end FinProb
end Work.Deep.Reed
end
section
open scoped BigOperators
namespace Work.Deep.Reed
namespace DependsOn
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} {S T : Finset ι} {A B : Set (∀ i, Ω i)}
end DependsOn
namespace FinProb
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def pi {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, FinProb (Ω i)) :
    FinProb (∀ i, Ω i) where
  wt := fun f => ∏ i, (μ i).wt (f i)
  wt_nonneg := fun f => Finset.prod_nonneg (fun i _ => (μ i).wt_nonneg (f i))
  wt_sum := by
    rw [← Fintype.prod_sum (fun i (x : Ω i) => (μ i).wt x)]
    simp [FinProb.wt_sum]
@[simp]
lemma pi_wt {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ : ∀ i, FinProb (Ω i))
    (f : ∀ i, Ω i) : (pi μ).wt f = ∏ i, (μ i).wt (f i) := rfl
end FinProb
end Work.Deep.Reed
end
section
open scoped BigOperators
namespace Work.Deep.Reed
namespace FinProb
variable {Ω : Type*} [Fintype Ω]
noncomputable def exp (μ : FinProb Ω) (X : Ω → ℝ) : ℝ := ∑ ω, μ.wt ω * X ω
lemma exp_nonneg (μ : FinProb Ω) {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ μ.exp X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.wt_nonneg ω) (h ω)
lemma exp_mono (μ : FinProb Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : μ.exp X ≤ μ.exp Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.wt_nonneg ω)
lemma exp_add (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.exp (fun ω => X ω + Y ω) = μ.exp X + μ.exp Y := by
  rw [exp, exp, exp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring
lemma exp_mul_left (μ : FinProb Ω) (c : ℝ) (X : Ω → ℝ) :
    μ.exp (fun ω => c * X ω) = c * μ.exp X := by
  rw [exp, exp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring
end FinProb
end Work.Deep.Reed
end
section
open scoped BigOperators
open Finset
namespace Work.Deep.Conc.BruhnJoos
open Work.Deep.Conc
theorem pi_uniform_prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → Type*}
    [∀ i, Fintype (π i)] (hne : ∀ i, Nonempty (π i)) (A : Set (∀ i, π i)) :
    (Work.Deep.Reed.FinProb.pi (fun i => Work.Deep.Reed.FinProb.uniform (π i))).prob A
      = Work.Deep.Conc.prob A := by
  classical
  haveI : ∀ i, Nonempty (π i) := hne
  rw [Work.Deep.Reed.FinProb.prob, Work.Deep.Conc.prob_eq_sum]
  simp only [Work.Deep.Reed.FinProb.pi_wt, Work.Deep.Reed.FinProb.uniform]
  have hterm : ∀ f : ∀ i, π i,
      (if f ∈ A then (∏ i, ((Fintype.card (π i) : ℝ))⁻¹) else 0)
        = Set.indicator A (fun _ => (1 : ℝ)) f * (∏ i, ((Fintype.card (π i) : ℝ))⁻¹) := by
    intro f
    rw [Set.indicator_apply]
    by_cases h : f ∈ A <;> simp [h]
  rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.sum_mul, div_eq_mul_inv,
    Finset.prod_inv_distrib, ← Nat.cast_prod, ← Fintype.card_pi]
end Work.Deep.Conc.BruhnJoos
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob
variable {ι : Type*} [Fintype ι]
noncomputable def disag {Ω : ι → Type*} (x y : ∀ i, Ω i) : ι → ℝ := by
  classical
  exact fun i => if x i = y i then 0 else 1
@[simp] lemma disag_eq_zero {Ω : ι → Type*} {x y : ∀ i, Ω i} {i : ι} :
    disag x y i = 0 ↔ x i = y i := by
  classical
  simp [disag]
lemma disag_eq_one {Ω : ι → Type*} {x y : ∀ i, Ω i} {i : ι} :
    disag x y i = 1 ↔ x i ≠ y i := by
  classical
  simp [disag]
lemma disag_le_one {Ω : ι → Type*} (x y : ∀ i, Ω i) (i : ι) : disag x y i ≤ 1 := by
  classical
  by_cases h : x i = y i <;> simp [disag, h]
noncomputable def sqnorm (p : ι → ℝ) : ℝ := ∑ i, p i ^ 2
lemma sqnorm_nonneg (p : ι → ℝ) : 0 ≤ sqnorm p :=
  Finset.sum_nonneg fun i _ => sq_nonneg _
lemma sqnorm_eq_zero {p : ι → ℝ} (h : sqnorm p = 0) : p = 0 := by
  funext i
  have hle : p i ^ 2 ≤ sqnorm p := by
    simpa [sqnorm] using
      (Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [h] at hle
  exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp (le_antisymm hle (sq_nonneg _))
lemma sqnorm_add_le {p q : ι → ℝ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    sqnorm (fun i => lam * p i + (1 - lam) * q i) ≤ lam * sqnorm p + (1 - lam) * sqnorm q := by
  rw [sqnorm, sqnorm, sqnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : (lam * p i + (1 - lam) * q i) ^ 2 ≤ lam * p i ^ 2 + (1 - lam) * q i ^ 2 := by
    nlinarith [sq_nonneg (p i - q i), mul_nonneg h0 (sub_nonneg.mpr h1)]
  exact h
def Uset {Ω : ι → Type*} (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : Set (ι → ℝ) :=
  {s | (∀ i, s i = 0 ∨ s i = 1) ∧ ∃ y ∈ A, ∀ i, s i = 0 → x i = y i}
noncomputable def Vset {Ω : ι → Type*} (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : Set (ι → ℝ) :=
  convexHull ℝ (Uset A x)
noncomputable def cdsq {Ω : ι → Type*} (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : ℝ :=
  sInf (sqnorm '' Vset A x)
noncomputable def cd {Ω : ι → Type*} (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) : ℝ :=
  Real.sqrt (cdsq A x)
section Basic
variable {Ω : ι → Type*}
lemma disag_mem_Uset {A : Set (∀ i, Ω i)} {x y : ∀ i, Ω i} (hy : y ∈ A) :
    disag x y ∈ Uset A x := by
  classical
  refine ⟨fun i => ?_, y, hy, fun i hi => ?_⟩
  · by_cases h : x i = y i <;> simp [disag, h]
  · exact (disag_eq_zero.mp hi)
lemma Uset_nonempty {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} (hA : A.Nonempty) :
    (Uset A x).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨_, disag_mem_Uset hy⟩
lemma Vset_nonempty {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} (hA : A.Nonempty) :
    (Vset A x).Nonempty :=
  (Uset_nonempty hA).mono (subset_convexHull ℝ _)
lemma bddBelow_sqnorm_Vset (A : Set (∀ i, Ω i)) (x : ∀ i, Ω i) :
    BddBelow (sqnorm '' Vset A x) :=
  ⟨0, by rintro q ⟨p, -, rfl⟩; exact sqnorm_nonneg p⟩
lemma cdsq_nonneg {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} : 0 ≤ cdsq A x := by
  rw [cdsq]
  by_cases h : (sqnorm '' Vset A x).Nonempty
  · refine le_csInf h fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := hq
    exact sqnorm_nonneg p
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
lemma cdsq_le_sqnorm {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} {p : ι → ℝ} (hp : p ∈ Vset A x) :
    cdsq A x ≤ sqnorm p :=
  csInf_le (bddBelow_sqnorm_Vset A x) ⟨p, hp, rfl⟩
lemma le_cdsq_of_forall {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} {C : ℝ}
    (hne : (Vset A x).Nonempty) (h : ∀ p ∈ Vset A x, C ≤ sqnorm p) : C ≤ cdsq A x := by
  refine le_csInf ?_ ?_
  · obtain ⟨p, hp⟩ := hne; exact ⟨sqnorm p, p, hp, rfl⟩
  · rintro q ⟨p, hp, rfl⟩; exact h p hp
lemma convex_halfspace {a : ι → ℝ} {D : ℝ} :
    Convex ℝ {p : ι → ℝ | D ≤ ∑ i, a i * p i} := by
  intro p hp q hq lam mu hl hm hlm
  simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
  have heq : ∑ i, a i * (lam * p i + mu * q i)
      = lam * (∑ i, a i * p i) + mu * (∑ i, a i * q i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  have h1 : lam * D ≤ lam * (∑ i, a i * p i) := mul_le_mul_of_nonneg_left hp hl
  have h2 : mu * D ≤ mu * (∑ i, a i * q i) := mul_le_mul_of_nonneg_left hq hm
  calc D = (lam + mu) * D := by rw [hlm, one_mul]
    _ = lam * D + mu * D := by ring
    _ ≤ _ := by linarith
theorem cdsq_ge_of_witness {A : Set (∀ i, Ω i)} {x : ∀ i, Ω i} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hA : A.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ y ∈ A, D ≤ ∑ i, a i * disag x y i) :
    D ^ 2 ≤ sqnorm a * cdsq A x := by
  have key : ∀ p ∈ Vset A x, D ≤ ∑ i, a i * p i := by
    intro p hp
    refine convexHull_min ?_ convex_halfspace hp
    rintro s ⟨h01, y, hy, hsy⟩
    have h1 : ∀ i, disag x y i ≤ s i := by
      intro i
      rcases h01 i with h | h
      · rw [disag_eq_zero.mpr (hsy i h), h]
      · rw [h]; exact disag_le_one x y i
    calc D ≤ ∑ i, a i * disag x y i := h y hy
      _ ≤ ∑ i, a i * s i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (ha i)
  rcases eq_or_lt_of_le (sqnorm_nonneg a) with h0 | h0
  · have hazero : a = 0 := sqnorm_eq_zero h0.symm
    obtain ⟨y, hy⟩ := hA
    have hy' := h y hy
    rw [hazero] at hy'
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hy'
    have hD0 : D = 0 := le_antisymm hy' hD
    rw [hD0, ← h0]
    simp
  · have hstep : D ^ 2 / sqnorm a ≤ cdsq A x := by
      refine le_cdsq_of_forall (Vset_nonempty hA) fun p hp => ?_
      have hp1 : D ≤ ∑ i, a i * p i := key p hp
      have hcs : (∑ i, a i * p i) ^ 2 ≤ sqnorm a * sqnorm p := by
        rw [sqnorm, sqnorm]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hD2 : D ^ 2 ≤ (∑ i, a i * p i) ^ 2 := by
        apply sq_le_sq'
        · linarith
        · exact hp1
      have hfin := le_trans hD2 hcs
      rw [div_le_iff₀ h0]
      linarith [hfin]
    rw [div_le_iff₀ h0] at hstep
    linarith [hstep]
end Basic
section Engine
def Engine (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (Ω : ι → Type*) [∀ i, Fintype (Ω i)] (μ : ∀ i, FinProb (Ω i)),
    (∀ i x, 0 < (μ i).wt x) → ∀ A : Set (∀ i, Ω i),
      (FinProb.pi μ).prob A * (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4)) ≤ 1
end Engine
end Work.Deep.Reed.Prob
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob
variable {α : Type*} [Fintype α]
lemma sqnorm_option (p : Option α → ℝ) :
    sqnorm p = p none ^ 2 + sqnorm (fun a => p (some a)) := by
  rw [sqnorm, Fintype.sum_option, sqnorm]
section Slice
variable {Ω : Option α → Type*} [∀ o, Fintype (Ω o)]
def glue (ω : Ω none) (x : ∀ a, Ω (some a)) : ∀ o, Ω o := fun o => o.casesOn ω x
def lift (c : ℝ) (p : α → ℝ) : Option α → ℝ := fun o => o.casesOn c p
@[simp] lemma lift_none (c : ℝ) (p : α → ℝ) : lift c p none = c := rfl
@[simp] lemma lift_some (c : ℝ) (p : α → ℝ) (a : α) : lift c p (some a) = p a := rfl
@[simp] lemma glue_none (ω : Ω none) (x : ∀ a, Ω (some a)) : glue ω x none = ω := rfl
@[simp] lemma glue_some (ω : Ω none) (x : ∀ a, Ω (some a)) (a : α) :
    glue ω x (some a) = x a := rfl
lemma sqnorm_lift (c : ℝ) (p : α → ℝ) : sqnorm (lift c p) = c ^ 2 + sqnorm p := by
  rw [sqnorm_option]
  simp
lemma lift_affine (a b : ℝ) (hab : a + b = 1) (p q : α → ℝ) :
    lift 1 (fun i => a * p i + b * q i) = fun o => a * lift 1 p o + b * lift 1 q o := by
  funext o; cases o <;> simp [lift, hab]
lemma lift0_affine (a b : ℝ) (p q : α → ℝ) :
    lift 0 (fun i => a * p i + b * q i) = fun o => a * lift 0 p o + b * lift 0 q o := by
  funext o; cases o <;> simp [lift]
lemma convex_preimage_lift0 {C : Set (Option α → ℝ)} (hC : Convex ℝ C) :
    Convex ℝ {p : α → ℝ | lift 0 p ∈ C} := by
  intro p hp q hq lam mu hl hm hlm
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hpq : (lam • p + mu • q : α → ℝ) = fun i => lam * p i + mu * q i := by
    funext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun o => lam * lift 0 p o + mu * lift 0 q o)
      = lam • (lift 0 p) + mu • (lift 0 q) := by
    funext o; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpq, lift0_affine, heq]
  exact hC hp hq hl hm hlm
lemma convex_preimage_lift1 {C : Set (Option α → ℝ)} (hC : Convex ℝ C) :
    Convex ℝ {p : α → ℝ | lift 1 p ∈ C} := by
  intro p hp q hq lam mu hl hm hlm
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hpq : (lam • p + mu • q : α → ℝ) = fun i => lam * p i + mu * q i := by
    funext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun o => lam * lift 1 p o + mu * lift 1 q o)
      = lam • (lift 1 p) + mu • (lift 1 q) := by
    funext o; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpq, lift_affine _ _ hlm, heq]
  exact hC hp hq hl hm hlm
lemma lift_zero_01 {s : α → ℝ} (h01 : ∀ i, s i = 0 ∨ s i = 1) :
    ∀ o, lift 0 s o = 0 ∨ lift 0 s o = 1 := by
  intro o; cases o with
  | none => exact Or.inl rfl
  | some a => exact h01 a
lemma lift_one_01 {s : α → ℝ} (h01 : ∀ i, s i = 0 ∨ s i = 1) :
    ∀ o, lift 1 s o = 0 ∨ lift 1 s o = 1 := by
  intro o; cases o with
  | none => exact Or.inr rfl
  | some a => exact h01 a
lemma lift_zero_agrees {s : α → ℝ} {ω : Ω none} {x y : ∀ a, Ω (some a)}
    (h : ∀ i, s i = 0 → x i = y i) :
    ∀ o, lift 0 s o = 0 → glue ω x o = glue ω y o := by
  intro o ho; cases o with
  | none => rfl
  | some a => exact h a ho
lemma lift_one_agrees {s : α → ℝ} {ω ω' : Ω none} {x y : ∀ a, Ω (some a)}
    (h : ∀ i, s i = 0 → x i = y i) :
    ∀ o, lift 1 s o = 0 → glue ω x o = glue ω' y o := by
  intro o ho; cases o with
  | none => exact absurd ho (by norm_num [lift])
  | some a => exact h a ho
lemma lift0_mem_Uset {A : Set (∀ o, Ω o)} {ω : Ω none} {x : ∀ a, Ω (some a)}
    {s : α → ℝ} (hs : s ∈ Uset {x : ∀ a, Ω (some a) | glue ω x ∈ A} x) :
    lift 0 s ∈ Uset A (glue ω x) := by
  obtain ⟨h01, y, hy, hys⟩ := hs
  exact ⟨lift_zero_01 h01, glue ω y, hy, lift_zero_agrees hys⟩
lemma lift1_mem_Uset {A : Set (∀ o, Ω o)} {ω : Ω none} {x : ∀ a, Ω (some a)}
    {t : α → ℝ} (ht : t ∈ Uset {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} x) :
    lift 1 t ∈ Uset A (glue ω x) := by
  obtain ⟨h01, y, ⟨ω', hy⟩, hys⟩ := ht
  exact ⟨lift_one_01 h01, glue ω' y, hy, lift_one_agrees hys⟩
theorem cdsq_option_le {A : Set (∀ o, Ω o)} {ω : Ω none} {x : ∀ a, Ω (some a)}
    (hne : (Uset {x : ∀ a, Ω (some a) | glue ω x ∈ A} x).Nonempty)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    cdsq A (glue ω x) ≤
      lam * cdsq {x : ∀ a, Ω (some a) | glue ω x ∈ A} x
        + (1 - lam) * cdsq {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} x
        + (1 - lam) ^ 2 := by
  set Aω : Set (∀ a, Ω (some a)) := {x : ∀ a, Ω (some a) | glue ω x ∈ A} with hAω
  set B : Set (∀ a, Ω (some a)) := {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} with hB
  have hAne : A.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨-, y, hy, -⟩ := hs
    exact ⟨glue ω y, hy⟩
  have hBne_set : B.Nonempty := by
    obtain ⟨z, hz⟩ := hAne
    refine ⟨fun a => z (some a), ?_⟩
    refine ⟨z none, ?_⟩
    have hzg : glue (z none) (fun a => z (some a)) = z := by funext o; cases o <;> rfl
    rw [hzg]; exact hz
  have hAωne : (Vset Aω x).Nonempty := hne.mono (subset_convexHull ℝ _)
  have hBne : (Vset B x).Nonempty :=
    (Uset_nonempty (x := x) (by simpa [hB] using hBne_set)).mono (subset_convexHull ℝ _)
  have hsub0 : Vset Aω x ⊆ {p : α → ℝ | lift 0 p ∈ Vset A (glue ω x)} := by
    refine convexHull_min ?_ (convex_preimage_lift0 (convex_convexHull ℝ _))
    intro s hs
    exact subset_convexHull ℝ _ (lift0_mem_Uset (ω := ω) (by simpa [hAω] using hs))
  have hsub1 : Vset B x ⊆ {p : α → ℝ | lift 1 p ∈ Vset A (glue ω x)} := by
    refine convexHull_min ?_ (convex_preimage_lift1 (convex_convexHull ℝ _))
    intro s hs
    exact subset_convexHull ℝ _ (lift1_mem_Uset (ω := ω) (by simpa [hB] using hs))
  have key : ∀ p₁ ∈ Vset Aω x, ∀ p₂ ∈ Vset B x,
      cdsq A (glue ω x) - (1 - lam) ^ 2 ≤ lam * sqnorm p₁ + (1 - lam) * sqnorm p₂ := by
    intro p₁ hp₁ p₂ hp₂
    have hmem : (fun o => lam * lift 0 p₁ o + (1 - lam) * lift 1 p₂ o) ∈ Vset A (glue ω x) :=
      (convex_convexHull ℝ _) (hsub0 hp₁) (hsub1 hp₂) h0 (by linarith) (by ring)
    have hbound := cdsq_le_sqnorm hmem
    have hlift : (fun o => lam * lift 0 p₁ o + (1 - lam) * lift 1 p₂ o)
        = lift (1 - lam) (fun a => lam * p₁ a + (1 - lam) * p₂ a) := by
      funext o; cases o <;> simp [lift]
    rw [hlift, sqnorm_lift] at hbound
    have hsum : sqnorm (fun a => lam * p₁ a + (1 - lam) * p₂ a)
        ≤ lam * sqnorm p₁ + (1 - lam) * sqnorm p₂ := sqnorm_add_le h0 h1
    linarith
  rcases eq_or_lt_of_le h0 with hlam0 | hlampos
  ·
    have hkey : ∀ p₂ ∈ Vset B x, cdsq A (glue ω x) - 1 ≤ sqnorm p₂ := by
      intro p₂ hp₂
      obtain ⟨p₁, hp₁⟩ := hAωne
      have hk := key p₁ hp₁ p₂ hp₂
      rw [← hlam0] at hk
      simpa using hk
    have hmain : cdsq A (glue ω x) - 1 ≤ cdsq B x := le_cdsq_of_forall hBne hkey
    rw [← hlam0]
    simpa using hmain
  · rcases lt_or_eq_of_le h1 with hlt1 | heq1
    ·
      have hstepA : ∀ p₂ ∈ Vset B x,
          cdsq A (glue ω x) - (1 - lam) ^ 2 - lam * cdsq Aω x ≤ (1 - lam) * sqnorm p₂ := by
        intro p₂ hp₂
        have hdiv : (cdsq A (glue ω x) - (1 - lam) ^ 2 - (1 - lam) * sqnorm p₂) / lam
            ≤ cdsq Aω x := by
          refine le_cdsq_of_forall hAωne fun p₁ hp₁ => ?_
          rw [div_le_iff₀ hlampos]
          have hk := key p₁ hp₁ p₂ hp₂
          linarith
        rw [div_le_iff₀ hlampos] at hdiv
        nlinarith [hdiv]
      have hstepB : (cdsq A (glue ω x) - (1 - lam) ^ 2 - lam * cdsq Aω x) / (1 - lam)
          ≤ cdsq B x := by
        refine le_cdsq_of_forall hBne fun p₂ hp₂ => ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hstepA p₂ hp₂]
      rw [div_le_iff₀ (by linarith)] at hstepB
      nlinarith [hstepB]
    ·
      have hkey : ∀ p₁ ∈ Vset Aω x, cdsq A (glue ω x) ≤ sqnorm p₁ := by
        intro p₁ hp₁
        obtain ⟨p₂, hp₂⟩ := hBne
        have hk := key p₁ hp₁ p₂ hp₂
        rw [heq1] at hk
        simpa using hk
      have hmain : cdsq A (glue ω x) ≤ cdsq Aω x := le_cdsq_of_forall hAωne hkey
      rw [heq1]
      simpa using hmain
theorem cdsq_option_le_succ {A : Set (∀ o, Ω o)} {ω : Ω none} {x : ∀ a, Ω (some a)}
    (hne : (Uset {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} x).Nonempty) :
    cdsq A (glue ω x) ≤ cdsq {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} x + 1 := by
  set B : Set (∀ a, Ω (some a)) := {x : ∀ a, Ω (some a) | ∃ ω', glue ω' x ∈ A} with hB
  have hsub1 : Vset B x ⊆ {p : α → ℝ | lift 1 p ∈ Vset A (glue ω x)} := by
    refine convexHull_min ?_ (convex_preimage_lift1 (convex_convexHull ℝ _))
    intro s hs
    exact subset_convexHull ℝ _ (lift1_mem_Uset (ω := ω) (by simpa [hB] using hs))
  have hBne : (Vset B x).Nonempty := hne.mono (subset_convexHull ℝ _)
  have key : ∀ p₂ ∈ Vset B x, cdsq A (glue ω x) ≤ sqnorm p₂ + 1 := by
    intro p₂ hp₂
    have hmem : lift 1 p₂ ∈ Vset A (glue ω x) := hsub1 hp₂
    have hbound := cdsq_le_sqnorm hmem
    rw [sqnorm_lift] at hbound
    linarith
  have : cdsq A (glue ω x) - 1 ≤ cdsq B x := by
    refine le_cdsq_of_forall hBne fun p₂ hp₂ => ?_
    have := key p₂ hp₂
    linarith
  linarith
end Slice
end Work.Deep.Reed.Prob
end
section
namespace Work.Deep.Reed.Prob.Certified
private theorem exp_le_one_div_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ 1 / (1 - t) := by
  have h0 : 0 < 1 - t := by linarith
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t)
    linarith
  rw [le_div_iff₀ h0, mul_comm (Real.exp t) (1 - t)]
  calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
private theorem exp_quarter_le : Real.exp (1/4) ≤ 4/3 := by
  have h := exp_le_one_div_one_sub (t := (1/4 : ℝ)) (by norm_num)
  have e : (1 : ℝ) / (1 - 1/4) = 4/3 := by norm_num
  rwa [e] at h
private theorem exp_neg_half_le : Real.exp (-(1/2 : ℝ)) ≤ 2/3 := by
  have h := exp_le_one_div_one_sub (t := -(1/2 : ℝ)) (by norm_num)
  have e : (1 : ℝ) / (1 - -(1/2)) = 2/3 := by norm_num
  rwa [e] at h
private theorem exp_quarter_add_exp_neg_half_le_two :
    Real.exp (1/4) + Real.exp (-(1/2 : ℝ)) ≤ 2 := by
  linarith [exp_quarter_le, exp_neg_half_le]
private theorem two_sub_exp_neg_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 2 - Real.exp (-t) := by
  have h : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith
private noncomputable def Hf (t : ℝ) : ℝ := Real.log (2 - Real.exp (-t)) - (t - t ^ 2)
private theorem Hf_zero : Hf 0 = 0 := by
  simp only [Hf, neg_zero, Real.exp_zero]
  norm_num
private theorem hasDerivAt_Hf (x : ℝ) (hx : 2 - Real.exp (-x) ≠ 0) :
    HasDerivAt Hf (Real.exp (-x) / (2 - Real.exp (-x)) - (1 - 2 * x)) x := by
  have h2 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-(Real.exp (-x))) x := by
    have h := h2.exp
    simpa only [neg_one_mul, mul_neg_one] using h
  have h1 : HasDerivAt (fun t : ℝ => 2 - Real.exp (-t)) (Real.exp (-x)) x := by
    have h := h3.const_sub 2
    simpa only [neg_neg] using h
  have h4 : HasDerivAt (fun t : ℝ => Real.log (2 - Real.exp (-t)))
      (Real.exp (-x) / (2 - Real.exp (-x))) x := h1.log hx
  have h6 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h5 : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * x) x :=
    (hasDerivAt_id x).sub h6
  exact h4.sub h5
private theorem deriv_Hf_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    0 ≤ Real.exp (-x) / (2 - Real.exp (-x)) - (1 - 2 * x) := by
  have hd : 0 < 2 - Real.exp (-x) := two_sub_exp_neg_pos hx0
  have key : (1 - 2 * x) * Real.exp x ≤ 1 - x := by
    rcases lt_or_eq_of_le hx1 with h | h
    · have h2x : 0 ≤ 1 - 2 * x := by linarith
      have he : Real.exp x ≤ 1 / (1 - x) := exp_le_one_div_one_sub (by linarith)
      have e1 : (1 - 2 * x) * Real.exp x ≤ (1 - 2 * x) * (1 / (1 - x)) :=
        mul_le_mul_of_nonneg_left he h2x
      have e2 : (1 - 2 * x) * (1 / (1 - x)) ≤ 1 - x := by
        have hpos : 0 < 1 - x := by linarith
        rw [mul_one_div, div_le_iff₀ hpos]
        nlinarith [sq_nonneg x]
      linarith
    · subst h
      norm_num
  have hN : 1 - 2 * x ≤ (1 - x) * Real.exp (-x) := by
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_right key (Real.exp_pos (-x)).le
    rw [mul_assoc, hmul, mul_one] at h
    exact h
  rw [sub_nonneg, le_div_iff₀ hd]
  have e : (1 - 2 * x) * (2 - Real.exp (-x))
      = 2 * (1 - 2 * x) - 2 * ((1 - x) * Real.exp (-x)) + Real.exp (-x) := by ring
  rw [e]
  linarith
private theorem Hf_mono : MonotoneOn Hf (Set.Icc 0 (1/2)) := by
  have hdiff : DifferentiableOn ℝ Hf (Set.Ioo (-(1/4)) 1) := by
    intro x hx
    have hlt : Real.exp (-x) ≤ 4/3 := by
      have h : Real.exp (-x) ≤ Real.exp (1/4) := by
        apply Real.exp_le_exp.mpr
        linarith [hx.1]
      linarith [exp_quarter_le]
    have hx2 : 2 - Real.exp (-x) ≠ 0 := by
      have : Real.exp (-x) < 2 := by linarith
      linarith
    exact (hasDerivAt_Hf x hx2).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1/2)) ?_ ?_ ?_
  · refine hdiff.continuousOn.mono ?_
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [interior_Icc]
    refine hdiff.mono ?_
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [interior_Icc]
    intro x hx
    have hx2 : 2 - Real.exp (-x) ≠ 0 := ne_of_gt (two_sub_exp_neg_pos hx.1.le)
    rw [(hasDerivAt_Hf x hx2).deriv]
    exact deriv_Hf_nonneg hx.1.le hx.2.le
private theorem exp_sub_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) :
    Real.exp (t - t ^ 2) ≤ 2 - Real.exp (-t) := by
  have hmem : t ∈ Set.Icc (0 : ℝ) (1/2) := ⟨ht0, ht1⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := ⟨le_refl _, by norm_num⟩
  have hmono := Hf_mono hmem0 hmem ht0
  rw [Hf_zero, Hf] at hmono
  exact (Real.le_log_iff_exp_le (two_sub_exp_neg_pos ht0)).mp (by linarith)
theorem js_lambda {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ Real.exp ((1 - lam) ^ 2 / 4) * r ^ (-lam) ≤ 2 - r := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.log r = -t := ⟨-Real.log r, by ring⟩
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have ht0 : 0 ≤ t := by linarith
  have htr : r = Real.exp (-t) := by
    rw [← ht, Real.exp_log hr0]
  have hrpow : ∀ lam : ℝ, r ^ (-lam) = Real.exp (lam * t) := by
    intro lam
    rw [Real.rpow_def_of_pos hr0, ht, neg_mul_neg, mul_comm t lam]
  by_cases h : t ≤ 1/2
  · refine ⟨1 - 2 * t, by linarith, by linarith, ?_⟩
    rw [hrpow, htr, ← Real.exp_add]
    have e1 : (1 - (1 - 2 * t)) ^ 2 / 4 + (1 - 2 * t) * t = t - t ^ 2 := by ring
    rw [e1]
    exact exp_sub_sq_le ht0 h
  · refine ⟨0, le_refl 0, by norm_num, ?_⟩
    have h1 : Real.exp (-t) ≤ Real.exp (-(1/2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (1/4) ≤ 2 - Real.exp (-t) := by
      linarith [h1, exp_quarter_add_exp_neg_half_le_two]
    simp only [sub_zero, pow_two, mul_one, neg_zero, Real.rpow_zero]
    rw [htr]
    exact h3
end Work.Deep.Reed.Prob.Certified
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob.Certified
private theorem rpow_mul_le_add {s t lam : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    s ^ lam * t ^ (1 - lam) ≤ lam * s + (1 - lam) * t := by
  have hAM := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 2))
    (w := ![lam, 1 - lam]) (z := ![s, t])
    (by intro i _; fin_cases i <;> simp [h0, sub_nonneg.mpr h1])
    (by simp [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> simp [hs, ht])
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using hAM
theorem exp_rpow_mul_le {Ω : Type*} [Fintype Ω] (ν : Work.Deep.Reed.FinProb Ω) {u v : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω) (hv : ∀ ω, 0 ≤ v ω) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ν.exp (fun ω => u ω ^ lam * v ω ^ (1 - lam))
      ≤ (ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam) := by
  classical
  rcases eq_or_ne lam 0 with rfl | hl0
  · simp [Real.rpow_zero, Real.rpow_one]
  rcases eq_or_ne lam 1 with rfl | hl1
  · simp [Real.rpow_zero, Real.rpow_one]
  have hlampos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hl0)
  have hlamlt1 : lam < 1 := lt_of_le_of_ne h1 hl1
  have h1mpos : 0 < 1 - lam := sub_pos.mpr hlamlt1
  have hEu : 0 ≤ ν.exp u := ν.exp_nonneg hu
  have hEv : 0 ≤ ν.exp v := ν.exp_nonneg hv
  have hkeyU : ν.exp u = 0 → ν.exp (fun ω => u ω ^ lam * v ω ^ (1 - lam)) = 0 := by
    intro hA
    have hsum : ∑ ω, ν.wt ω * u ω = 0 := by
      have h := hA; rwa [Work.Deep.Reed.FinProb.exp] at h
    rw [Work.Deep.Reed.FinProb.exp]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hwu : ν.wt ω * u ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun ω => ν.wt ω * u ω)
        (fun ω _ => mul_nonneg (ν.wt_nonneg ω) (hu ω))).mp hsum ω (Finset.mem_univ ω)
    rcases eq_or_lt_of_le (ν.wt_nonneg ω) with hw | hw
    · rw [← hw, zero_mul]
    · have hu0 : u ω = 0 := by
        rcases eq_or_lt_of_le (hu ω) with h | h
        · exact h.symm
        · have hpos : 0 < ν.wt ω * u ω := mul_pos hw h
          rw [hwu] at hpos
          exact absurd hpos (lt_irrefl 0)
      rw [hu0, Real.zero_rpow hl0, zero_mul, mul_zero]
  have hkeyV : ν.exp v = 0 → ν.exp (fun ω => u ω ^ lam * v ω ^ (1 - lam)) = 0 := by
    intro hB
    have hsum : ∑ ω, ν.wt ω * v ω = 0 := by
      have h := hB; rwa [Work.Deep.Reed.FinProb.exp] at h
    rw [Work.Deep.Reed.FinProb.exp]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hwv : ν.wt ω * v ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun ω => ν.wt ω * v ω)
        (fun ω _ => mul_nonneg (ν.wt_nonneg ω) (hv ω))).mp hsum ω (Finset.mem_univ ω)
    rcases eq_or_lt_of_le (ν.wt_nonneg ω) with hw | hw
    · rw [← hw, zero_mul]
    · have hv0 : v ω = 0 := by
        rcases eq_or_lt_of_le (hv ω) with h | h
        · exact h.symm
        · have hpos : 0 < ν.wt ω * v ω := mul_pos hw h
          rw [hwv] at hpos
          exact absurd hpos (lt_irrefl 0)
      rw [hv0, Real.zero_rpow h1mpos.ne', mul_zero, mul_zero]
  rcases eq_or_ne (ν.exp u) 0 with hA | hA
  · rw [hkeyU hA, hA, Real.zero_rpow hl0, zero_mul]
  rcases eq_or_ne (ν.exp v) 0 with hB | hB
  · rw [hkeyV hB, hB, Real.zero_rpow h1mpos.ne', mul_zero]
  have hApos : 0 < ν.exp u := lt_of_le_of_ne hEu (Ne.symm hA)
  have hBpos : 0 < ν.exp v := lt_of_le_of_ne hEv (Ne.symm hB)
  have hnorm : ν.exp (fun ω => (u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam)) ≤ 1 := by
    have hpt : ∀ ω, (u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam)
        ≤ lam * (u ω / ν.exp u) + (1 - lam) * (v ω / ν.exp v) :=
      fun ω => rpow_mul_le_add (div_nonneg (hu ω) hApos.le) (div_nonneg (hv ω) hBpos.le) h0 h1
    have hexpu : ν.exp (fun ω => u ω / ν.exp u) = 1 := by
      have h : (fun ω => u ω / ν.exp u) = (fun ω => (ν.exp u)⁻¹ * u ω) := by
        funext ω; rw [div_eq_inv_mul]
      rw [h, ν.exp_mul_left, inv_mul_cancel₀ hA]
    have hexpv : ν.exp (fun ω => v ω / ν.exp v) = 1 := by
      have h : (fun ω => v ω / ν.exp v) = (fun ω => (ν.exp v)⁻¹ * v ω) := by
        funext ω; rw [div_eq_inv_mul]
      rw [h, ν.exp_mul_left, inv_mul_cancel₀ hB]
    calc ν.exp (fun ω => (u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam))
        ≤ ν.exp (fun ω => lam * (u ω / ν.exp u) + (1 - lam) * (v ω / ν.exp v)) :=
          ν.exp_mono hpt
      _ = lam * ν.exp (fun ω => u ω / ν.exp u) + (1 - lam) * ν.exp (fun ω => v ω / ν.exp v) := by
          rw [ν.exp_add, ν.exp_mul_left, ν.exp_mul_left]
      _ = 1 := by rw [hexpu, hexpv]; ring
  have hmain : ν.exp (fun ω => u ω ^ lam * v ω ^ (1 - lam))
      = (ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam)
        * ν.exp (fun ω => (u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam)) := by
    have hfun : (fun ω => u ω ^ lam * v ω ^ (1 - lam))
        = (fun ω => ((ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam))
            * ((u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam))) := by
      funext ω
      have hu' : u ω ^ lam = (ν.exp u) ^ lam * (u ω / ν.exp u) ^ lam := by
        rw [← Real.mul_rpow hApos.le (div_nonneg (hu ω) hApos.le), mul_div_cancel₀ (u ω) hA]
      have hv' : v ω ^ (1 - lam) = (ν.exp v) ^ (1 - lam) * (v ω / ν.exp v) ^ (1 - lam) := by
        rw [← Real.mul_rpow hBpos.le (div_nonneg (hv ω) hBpos.le), mul_div_cancel₀ (v ω) hB]
      rw [hu', hv']; ring
    rw [hfun, ν.exp_mul_left]
  rw [hmain]
  calc (ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam)
        * ν.exp (fun ω => (u ω / ν.exp u) ^ lam * (v ω / ν.exp v) ^ (1 - lam))
      ≤ (ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam) * 1 :=
        mul_le_mul_of_nonneg_left hnorm
          (mul_nonneg (Real.rpow_nonneg hApos.le lam) (Real.rpow_nonneg hBpos.le (1 - lam)))
    _ = (ν.exp u) ^ lam * (ν.exp v) ^ (1 - lam) := mul_one _
end Work.Deep.Reed.Prob.Certified
end
section
namespace Work.Deep.Reed.Prob.Certified
theorem assembly_sum {ι : Type*} [Fintype ι] (w π I : ι → ℝ) (Pb Pa : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hPb : 0 < Pb) (hPa0 : 0 ≤ Pa)
    (hPa : Pa ≤ ∑ i, w i * π i) (hper : ∀ i, Pb * I i ≤ 2 - π i / Pb) :
    Pa * ∑ i, w i * I i ≤ 1 := by
  have hI2 : ∀ i, Pb * Pb * I i ≤ 2 * Pb - π i := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hper i) hPb.le
    have e : Pb * (2 - π i / Pb) = 2 * Pb - π i := by field_simp
    rw [← mul_assoc, e] at h
    exact h
  have hA : Pb * Pb * ∑ i, w i * I i ≤ 2 * Pb - ∑ i, w i * π i := by
    calc Pb * Pb * ∑ i, w i * I i
        = ∑ i, Pb * Pb * (w i * I i) := by rw [Finset.mul_sum]
      _ = ∑ i, w i * (Pb * Pb * I i) := Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, w i * (2 * Pb - π i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hI2 i) (hw i)
      _ = 2 * Pb - ∑ i, w i * π i := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
          ring
  have hC : Pa * (2 * Pb - ∑ i, w i * π i) ≤ Pb * Pb := by
    have hpaπ : Pa * Pa ≤ Pa * (∑ i, w i * π i) := mul_le_mul_of_nonneg_left hPa hPa0
    have hsq : 0 ≤ Pa * Pa - 2 * Pa * Pb + Pb * Pb := by
      have h : 0 ≤ (Pa - Pb) * (Pa - Pb) := mul_self_nonneg _
      have e : (Pa - Pb) * (Pa - Pb) = Pa * Pa - 2 * Pa * Pb + Pb * Pb := by ring
      rwa [e] at h
    have hgoal : Pa * (2 * Pb - ∑ i, w i * π i) = 2 * Pa * Pb - Pa * (∑ i, w i * π i) := by
      ring
    rw [hgoal]
    linarith
  have hB : Pa * (Pb * Pb * ∑ i, w i * I i) ≤ Pa * (2 * Pb - ∑ i, w i * π i) :=
    mul_le_mul_of_nonneg_left hA hPa0
  have e2 : Pa * (Pb * Pb * ∑ i, w i * I i) = Pb * Pb * (Pa * ∑ i, w i * I i) := by ring
  rw [e2] at hB
  by_contra hcon
  have hcon' : 1 < Pa * ∑ i, w i * I i := not_le.mp hcon
  have hlt : Pb * Pb * 1 < Pb * Pb * (Pa * ∑ i, w i * I i) :=
    mul_lt_mul_of_pos_left hcon' (mul_pos hPb hPb)
  rw [mul_one] at hlt
  linarith
end Work.Deep.Reed.Prob.Certified
end
section
open scoped BigOperators
universe u v w w'
namespace Work.Deep.Reed.Prob.Certified
noncomputable def vecReindex {α β : Type*} (e : α ≃ β) (s : α → ℝ) : β → ℝ :=
  fun b => s (e.symm b)
@[simp] lemma vecReindex_apply {α β : Type*} (e : α ≃ β) (s : α → ℝ) (b : β) :
    vecReindex e s b = s (e.symm b) := rfl
lemma isLinearMap_vecReindex {α β : Type*} (e : α ≃ β) : IsLinearMap ℝ (vecReindex e) := by
  refine ⟨fun s t => ?_, fun c s => ?_⟩
  · funext b
    simp [vecReindex]
  · funext b
    simp [vecReindex, smul_eq_mul]
lemma sqnorm_vecReindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (s : α → ℝ) :
    sqnorm (vecReindex e s) = sqnorm s := by
  show ∑ b, vecReindex e s b ^ 2 = ∑ a, s a ^ 2
  simp only [vecReindex_apply]
  exact Equiv.sum_comp e.symm (fun a => s a ^ 2)
lemma image_convexHull_vecReindex {α β : Type*} (e : α ≃ β) (s : Set (α → ℝ)) :
    vecReindex e '' convexHull ℝ s = convexHull ℝ (vecReindex e '' s) :=
  (isLinearMap_vecReindex e).image_convexHull s
section IndexTransfer
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (e : α ≃ β) {Ψ : β → Type w} [∀ b, Fintype (Ψ b)]
lemma vecReindex_mem_Uset {A : Set (∀ b, Ψ b)} {g : ∀ b, Ψ b} {s : α → ℝ}
    (hs : s ∈ Uset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g)) :
    vecReindex e s ∈ Uset A g := by
  obtain ⟨h01, y, hy, hys⟩ := hs
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨fun b => h01 (e.symm b), y', hy', fun b hb => ?_⟩
  have h1 := hys (e.symm b) hb
  simp only [Equiv.piCongrLeft_symm_apply] at h1
  exact (Equiv.apply_symm_apply e b) ▸ h1
lemma vecReindex_image_Vset_subset {A : Set (∀ b, Ψ b)} {g : ∀ b, Ψ b} :
    vecReindex e ''
        Vset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g)
      ⊆ Vset A g := by
  have hU : vecReindex e ''
        Uset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g)
      ⊆ Uset A g := by
    rintro _ ⟨p, hp, rfl⟩
    exact vecReindex_mem_Uset e hp
  show vecReindex e ''
        convexHull ℝ (Uset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g))
      ⊆ convexHull ℝ (Uset A g)
  rw [image_convexHull_vecReindex]
  exact convexHull_min (fun q hq => subset_convexHull ℝ _ (hU hq)) (convex_convexHull ℝ _)
lemma cdsq_shift_le {A : Set (∀ b, Ψ b)} (hA : A.Nonempty) (g : ∀ b, Ψ b) :
    cdsq A g ≤ cdsq ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g) := by
  have hne : (Vset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g)).Nonempty :=
    Vset_nonempty (hA.image _)
  have hne' :
      (sqnorm '' Vset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g)).Nonempty :=
    hne.image _
  show cdsq A g ≤
    sInf (sqnorm '' Vset ((Equiv.piCongrLeft Ψ e).symm '' A) ((Equiv.piCongrLeft Ψ e).symm g))
  refine le_csInf hne' fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := hq
  have hp' : vecReindex e p ∈ Vset A g := vecReindex_image_Vset_subset e ⟨p, hp, rfl⟩
  calc cdsq A g ≤ sqnorm (vecReindex e p) := cdsq_le_sqnorm hp'
    _ = sqnorm p := sqnorm_vecReindex e p
lemma pi_wt_shift {μ' : ∀ b, FinProb (Ψ b)} (g : ∀ b, Ψ b) :
    (FinProb.pi (fun a => μ' (e a))).wt ((Equiv.piCongrLeft Ψ e).symm g)
      = (FinProb.pi μ').wt g := by
  rw [FinProb.pi_wt, FinProb.pi_wt]
  rw [← Equiv.prod_comp e (fun b => (μ' b).wt (g b))]
  exact Finset.prod_congr rfl fun a _ => by simp
lemma prob_shift {μ' : ∀ b, FinProb (Ψ b)} (A : Set (∀ b, Ψ b)) :
    (FinProb.pi (fun a => μ' (e a))).prob ((Equiv.piCongrLeft Ψ e).symm '' A)
      = (FinProb.pi μ').prob A := by
  classical
  rw [FinProb.prob, FinProb.prob]
  refine (Finset.sum_bij (s := (Finset.univ : Finset (∀ b, Ψ b)))
      (t := (Finset.univ : Finset (∀ a, Ψ (e a))))
      (f := fun g => if g ∈ A then (FinProb.pi μ').wt g else 0)
      (g := fun f => if f ∈ (Equiv.piCongrLeft Ψ e).symm '' A
        then (FinProb.pi (fun a => μ' (e a))).wt f else 0)
      (fun g (_ : g ∈ (Finset.univ : Finset (∀ b, Ψ b))) => (Equiv.piCongrLeft Ψ e).symm g)
      (fun g _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ h => (Equiv.piCongrLeft Ψ e).symm.injective h)
      (fun f _ => ⟨(Equiv.piCongrLeft Ψ e) f, Finset.mem_univ _, by simp⟩)
      (fun g _ => ?_)).symm
  by_cases hg : g ∈ A
  · have hgm : (Equiv.piCongrLeft Ψ e).symm g ∈ (Equiv.piCongrLeft Ψ e).symm '' A :=
      ⟨g, hg, rfl⟩
    rw [if_pos hg, if_pos hgm, pi_wt_shift e g]
  · have hgm : ¬ ((Equiv.piCongrLeft Ψ e).symm g ∈ (Equiv.piCongrLeft Ψ e).symm '' A) := by
      rintro ⟨y, hy, hyy⟩
      exact hg ((Equiv.piCongrLeft Ψ e).symm.injective hyy ▸ hy)
    rw [if_neg hg, if_neg hgm]
lemma exp_shift_le {μ' : ∀ b, FinProb (Ψ b)} (A : Set (∀ b, Ψ b)) (hA : A.Nonempty) :
    (FinProb.pi μ').exp (fun g => Real.exp (cdsq A g / 4)) ≤
      (FinProb.pi (fun a => μ' (e a))).exp
        (fun f => Real.exp (cdsq ((Equiv.piCongrLeft Ψ e).symm '' A) f / 4)) := by
  rw [FinProb.exp, FinProb.exp]
  calc ∑ g, (FinProb.pi μ').wt g * Real.exp (cdsq A g / 4)
      ≤ ∑ g, (FinProb.pi (fun a => μ' (e a))).wt ((Equiv.piCongrLeft Ψ e).symm g)
            * Real.exp (cdsq ((Equiv.piCongrLeft Ψ e).symm '' A)
                ((Equiv.piCongrLeft Ψ e).symm g) / 4) := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [pi_wt_shift e g]
        refine mul_le_mul_of_nonneg_left ?_ ((FinProb.pi μ').wt_nonneg g)
        refine Real.exp_le_exp.mpr ?_
        linarith [cdsq_shift_le (Ψ := Ψ) e hA g]
    _ = ∑ f, (FinProb.pi (fun a => μ' (e a))).wt f
            * Real.exp (cdsq ((Equiv.piCongrLeft Ψ e).symm '' A) f / 4) :=
        Equiv.sum_comp (Equiv.piCongrLeft Ψ e).symm
          (fun f => (FinProb.pi (fun a => μ' (e a))).wt f
            * Real.exp (cdsq ((Equiv.piCongrLeft Ψ e).symm '' A) f / 4))
end IndexTransfer
theorem engine_equiv_transfer {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (h : Work.Deep.Reed.Prob.Engine.{u, w} α) :
    Work.Deep.Reed.Prob.Engine.{v, w} β := by
  intro Ψ' instΨ μ' hμ' A'
  by_cases hA' : A' = ∅
  · rw [hA', FinProb.prob_empty, zero_mul]
    norm_num
  · have hAne : A'.Nonempty := Set.nonempty_iff_ne_empty.mpr hA'
    have hprob : (FinProb.pi μ').prob A'
        = (FinProb.pi (fun a => μ' (e a))).prob ((Equiv.piCongrLeft Ψ' e).symm '' A') :=
      (prob_shift (Ψ := Ψ') e A' (μ' := μ')).symm
    have hexp := exp_shift_le (Ψ := Ψ') e A' hAne (μ' := μ')
    have hmain := h (Ω := fun a => Ψ' (e a)) (μ := fun a => μ' (e a))
      (fun a x => hμ' (e a) x) ((Equiv.piCongrLeft Ψ' e).symm '' A')
    have hnn : 0 ≤ (FinProb.pi (fun a => μ' (e a))).prob ((Equiv.piCongrLeft Ψ' e).symm '' A') :=
      FinProb.prob_nonneg _ _
    calc (FinProb.pi μ').prob A' * (FinProb.pi μ').exp (fun g => Real.exp (cdsq A' g / 4))
        = (FinProb.pi (fun a => μ' (e a))).prob ((Equiv.piCongrLeft Ψ' e).symm '' A')
            * (FinProb.pi μ').exp (fun g => Real.exp (cdsq A' g / 4)) := by rw [hprob]
        _ ≤ (FinProb.pi (fun a => μ' (e a))).prob ((Equiv.piCongrLeft Ψ' e).symm '' A')
            * (FinProb.pi (fun a => μ' (e a))).exp
                (fun f => Real.exp (cdsq ((Equiv.piCongrLeft Ψ' e).symm '' A') f / 4)) :=
            mul_le_mul_of_nonneg_left hexp hnn
        _ ≤ 1 := hmain
noncomputable def probComap {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (θ : Ω ≃ Ω')
    (μ : FinProb Ω') : FinProb Ω where
  wt x := μ.wt (θ x)
  wt_nonneg x := μ.wt_nonneg (θ x)
  wt_sum := by
    rw [← μ.wt_sum]
    exact Equiv.sum_comp θ μ.wt
@[simp] lemma probComap_wt {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (θ : Ω ≃ Ω')
    (μ : FinProb Ω') (x : Ω) : (probComap θ μ).wt x = μ.wt (θ x) := rfl
noncomputable def piEquiv {ι : Type*} {Ω Ω' : ι → Type*} (θ : ∀ i, Ω i ≃ Ω' i) :
    (∀ i, Ω i) ≃ (∀ i, Ω' i) where
  toFun x i := θ i (x i)
  invFun y i := (θ i).symm (y i)
  left_inv x := funext fun i => (θ i).symm_apply_apply (x i)
  right_inv y := funext fun i => (θ i).apply_symm_apply (y i)
@[simp] lemma piEquiv_apply {ι : Type*} {Ω Ω' : ι → Type*} (θ : ∀ i, Ω i ≃ Ω' i)
    (x : ∀ i, Ω i) (i : ι) : piEquiv θ x i = θ i (x i) := rfl
@[simp] lemma piEquiv_symm_apply {ι : Type*} {Ω Ω' : ι → Type*} (θ : ∀ i, Ω i ≃ Ω' i)
    (y : ∀ i, Ω' i) (i : ι) : (piEquiv θ).symm y i = (θ i).symm (y i) := rfl
section Fiberwise
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {Ω Ω' : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)]
variable (θ : ∀ i, Ω i ≃ Ω' i)
lemma pi_wt_probComap {ν : ∀ i, FinProb (Ω' i)} (x : ∀ i, Ω i) :
    (FinProb.pi (fun i => probComap (θ i) (ν i))).wt x
      = (FinProb.pi ν).wt (piEquiv θ x) := by
  rw [FinProb.pi_wt, FinProb.pi_wt]
  exact Finset.prod_congr rfl fun i _ => by simp
lemma Uset_piEquiv_preimage {B : Set (∀ i, Ω' i)} (x : ∀ i, Ω i) :
    Uset (piEquiv θ ⁻¹' B) x = Uset B (piEquiv θ x) := by
  ext s
  constructor
  · rintro ⟨h01, y, hy, hys⟩
    refine ⟨h01, piEquiv θ y, hy, fun i hi => ?_⟩
    simpa using congrArg (θ i) (hys i hi)
  · rintro ⟨h01, z, hz, hzs⟩
    have hz' : (piEquiv θ) ((piEquiv θ).symm z) ∈ B := by simpa using hz
    refine ⟨h01, (piEquiv θ).symm z, hz', fun i hi => ?_⟩
    have h := hzs i hi
    simp only [piEquiv_apply] at h
    have h3 : (θ i).symm (θ i (x i)) = (θ i).symm (z i) := congrArg (θ i).symm h
    rw [piEquiv_symm_apply]
    rwa [(θ i).symm_apply_apply (x i)] at h3
lemma cdsq_piEquiv_preimage {B : Set (∀ i, Ω' i)} (x : ∀ i, Ω i) :
    cdsq (piEquiv θ ⁻¹' B) x = cdsq B (piEquiv θ x) := by
  simp only [cdsq, Vset, Uset_piEquiv_preimage]
lemma prob_piEquiv_preimage {ν : ∀ i, FinProb (Ω' i)} (B : Set (∀ i, Ω' i)) :
    (FinProb.pi (fun i => probComap (θ i) (ν i))).prob (piEquiv θ ⁻¹' B)
      = (FinProb.pi ν).prob B := by
  classical
  rw [FinProb.prob, FinProb.prob]
  rw [← Equiv.sum_comp (piEquiv θ) (fun y => if y ∈ B then (FinProb.pi ν).wt y else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : piEquiv θ x ∈ B
  · have hx' : x ∈ piEquiv θ ⁻¹' B := hx
    rw [if_pos hx', if_pos hx, pi_wt_probComap]
  · have hx' : ¬ (x ∈ piEquiv θ ⁻¹' B) := hx
    rw [if_neg hx', if_neg hx]
lemma exp_piEquiv_preimage {ν : ∀ i, FinProb (Ω' i)} (B : Set (∀ i, Ω' i)) :
    (FinProb.pi (fun i => probComap (θ i) (ν i))).exp
        (fun x => Real.exp (cdsq (piEquiv θ ⁻¹' B) x / 4))
      = (FinProb.pi ν).exp (fun y => Real.exp (cdsq B y / 4)) := by
  rw [FinProb.exp, FinProb.exp]
  rw [← Equiv.sum_comp (piEquiv θ)
    (fun y => (FinProb.pi ν).wt y * Real.exp (cdsq B y / 4))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pi_wt_probComap, cdsq_piEquiv_preimage]
end Fiberwise
theorem engine_univ_raise {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h : Work.Deep.Reed.Prob.Engine.{u, w} ι) : Work.Deep.Reed.Prob.Engine.{u, w'} ι := by
  classical
  intro Ψ instΨ ν hν B
  let θ : ∀ i, ULift.{w, 0} (Fin (Fintype.card (Ψ i))) ≃ Ψ i :=
    fun i => Equiv.ulift.trans (Fintype.equivFin (Ψ i)).symm
  have hmain := h (Ω := fun i => ULift.{w, 0} (Fin (Fintype.card (Ψ i))))
    (μ := fun i => probComap (θ i) (ν i)) (by intro i x; exact hν i (θ i x))
    ((piEquiv θ) ⁻¹' B)
  rwa [prob_piEquiv_preimage θ B, exp_piEquiv_preimage θ B] at hmain
theorem engine_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (h : Work.Deep.Reed.Prob.Engine α) : Work.Deep.Reed.Prob.Engine β :=
  engine_equiv_transfer e (engine_univ_raise h)
end Work.Deep.Reed.Prob.Certified
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob.Certified
theorem pi_prob_option {α : Type*} [Fintype α] [DecidableEq α] {Ω : Option α → Type*}
    [∀ o, Fintype (Ω o)] (μ : ∀ o, Work.Deep.Reed.FinProb (Ω o)) (A : Set (∀ o, Ω o)) :
    (Work.Deep.Reed.FinProb.pi μ).prob A
      = ∑ ω : Ω none, (μ none).wt ω *
          (Work.Deep.Reed.FinProb.pi (fun a => μ (some a))).prob
            {x : ∀ a, Ω (some a) | (fun o => o.casesOn ω x) ∈ A} := by
  classical
  have hfun : ∀ f : ∀ o, Ω o,
      (fun o => o.casesOn (f none) (fun a => f (some a))) = f :=
    fun f => funext fun o => by cases o <;> rfl
  have hwtsplit : ∀ f : ∀ o, Ω o,
      ∏ o, (μ o).wt (f o) = (μ none).wt (f none) * ∏ a, (μ (some a)).wt (f (some a)) :=
    fun f => Fintype.prod_option (fun o => (μ o).wt (f o))
  have hpt : ∀ f : ∀ o, Ω o,
      (if f ∈ A then ∏ o, (μ o).wt (f o) else 0)
      = (if (fun o => o.casesOn (f none) (fun a => f (some a))) ∈ A
          then (μ none).wt (f none) * ∏ a, (μ (some a)).wt (f (some a)) else 0) := by
    intro f
    by_cases hf : f ∈ A
    · rw [if_pos hf, if_pos (by rw [hfun f]; exact hf), hwtsplit f]
    · rw [if_neg hf, if_neg (by rw [hfun f]; exact hf)]
  calc (Work.Deep.Reed.FinProb.pi μ).prob A
      = ∑ f : ∀ o, Ω o, (if f ∈ A then ∏ o, (μ o).wt (f o) else 0) := by
        simp only [FinProb.prob, FinProb.pi_wt]
    _ = ∑ f : ∀ o, Ω o, (if (fun o => o.casesOn (f none) (fun a => f (some a))) ∈ A
          then (μ none).wt (f none) * ∏ a, (μ (some a)).wt (f (some a)) else 0) :=
        Finset.sum_congr rfl fun f _ => hpt f
    _ = ∑ p : Ω none × ∀ a, Ω (some a),
          (if (fun o => o.casesOn p.1 p.2) ∈ A
            then (μ none).wt p.1 * ∏ a, (μ (some a)).wt (p.2 a) else 0) :=
        Equiv.sum_comp (Equiv.piOptionEquivProd (β := Ω))
          (fun p : Ω none × ∀ a, Ω (some a) =>
            if (fun o => o.casesOn p.1 p.2) ∈ A
              then (μ none).wt p.1 * ∏ a, (μ (some a)).wt (p.2 a) else 0)
    _ = ∑ ω : Ω none, (μ none).wt ω *
          (Work.Deep.Reed.FinProb.pi (fun a => μ (some a))).prob
            {x : ∀ a, Ω (some a) | (fun o => o.casesOn ω x) ∈ A} := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [FinProb.prob, FinProb.pi_wt]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_ite, mul_zero, Set.mem_ofPred_eq]
end Work.Deep.Reed.Prob.Certified
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob.Certified
theorem pi_exp_option {α : Type*} [Fintype α] [DecidableEq α] {Ω : Option α → Type*}
    [∀ o, Fintype (Ω o)] (μ : ∀ o, Work.Deep.Reed.FinProb (Ω o)) (Φ : (∀ o, Ω o) → ℝ) :
    (Work.Deep.Reed.FinProb.pi μ).exp Φ
      = ∑ ω : Ω none, (μ none).wt ω *
          (Work.Deep.Reed.FinProb.pi (fun a => μ (some a))).exp
            (fun x : ∀ a, Ω (some a) => Φ (fun o => o.casesOn ω x)) := by
  classical
  have hbij : Function.Bijective (fun f : ∀ o, Ω o => (f none, fun a => f (some a))) := by
    refine ⟨?_, ?_⟩
    · intro f g h
      have h1 : f none = g none := congrArg Prod.fst h
      have h2 : (fun a => f (some a)) = (fun a => g (some a)) := congrArg Prod.snd h
      funext o
      cases o with
      | none => exact h1
      | some a => exact congrFun h2 a
    · rintro ⟨ω, x⟩
      exact ⟨fun o => o.casesOn ω x, rfl⟩
  have hpt : ∀ f : ∀ o, Ω o,
      (∏ o : Option α, (μ o).wt (f o)) * Φ f
        = ((μ none).wt (f none) * ∏ a : α, (μ (some a)).wt (f (some a)))
            * Φ (fun o => o.casesOn (f none) (fun a => f (some a))) := by
    intro f
    have h1 : ∏ o : Option α, (μ o).wt (f o)
        = (μ none).wt (f none) * ∏ a : α, (μ (some a)).wt (f (some a)) :=
      Fintype.prod_option (fun o => (μ o).wt (f o))
    have h2 : (fun o => o.casesOn (f none) (fun a => f (some a))) = f := by
      funext o
      cases o <;> rfl
    rw [h1, h2]
  calc (Work.Deep.Reed.FinProb.pi μ).exp Φ
      = ∑ f : ∀ o, Ω o, (∏ o : Option α, (μ o).wt (f o)) * Φ f := rfl
    _ = ∑ p : (Ω none) × (∀ a, Ω (some a)),
        ((μ none).wt p.1 * ∏ a : α, (μ (some a)).wt (p.2 a))
          * Φ (fun o => o.casesOn p.1 p.2) := by
          exact Fintype.sum_bijective (fun f : ∀ o, Ω o => (f none, fun a => f (some a))) hbij
            (fun f => (∏ o : Option α, (μ o).wt (f o)) * Φ f)
            (fun p => ((μ none).wt p.1 * ∏ a : α, (μ (some a)).wt (p.2 a))
              * Φ (fun o => o.casesOn p.1 p.2)) hpt
    _ = ∑ ω : Ω none, ∑ x : ∀ a, Ω (some a),
        ((μ none).wt ω * ∏ a : α, (μ (some a)).wt (x a))
          * Φ (fun o => o.casesOn ω x) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ ω : Ω none, (μ none).wt ω * (∑ x : ∀ a, Ω (some a),
        (∏ a : α, (μ (some a)).wt (x a)) * Φ (fun o => o.casesOn ω x)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ =>
            Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ ω : Ω none, (μ none).wt ω *
        (Work.Deep.Reed.FinProb.pi (fun a => μ (some a))).exp
          (fun x : ∀ a, Ω (some a) => Φ (fun o => o.casesOn ω x)) := rfl
end Work.Deep.Reed.Prob.Certified
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob
section Helpers
variable {ι : Type*}
lemma prob_pos_of_fullSupport {Ω : Type*} [Fintype Ω] (ν : FinProb Ω)
    (h : ∀ x, 0 < ν.wt x) {A : Set Ω} (hA : A.Nonempty) : 0 < ν.prob A := by
  classical
  obtain ⟨x, hx⟩ := hA
  have hle : ν.wt x ≤ ν.prob A := by
    rw [FinProb.prob]
    have := Finset.single_le_sum (f := fun y => if y ∈ A then ν.wt y else 0)
      (fun y _ => by by_cases hy : y ∈ A <;> simp [hy, le_of_lt (h y)]) (Finset.mem_univ x)
    simpa [hx] using this
  linarith [h x]
lemma exp_quarter_lt_two : Real.exp (1/4 : ℝ) < 2 := by
  have h2 : Real.exp (1/4 : ℝ) ^ 2 = Real.exp (1/2 : ℝ) := by
    rw [pow_two, ← Real.exp_add]; norm_num
  have h3 : Real.exp (1/2 : ℝ) < (2:ℝ) ^ 2 := by
    have hlt : Real.exp (1/2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]
  nlinarith [Real.exp_pos (1/4 : ℝ), h2, h3]
end Helpers
section Base
theorem engine_pempty : Engine PEmpty := by
  intro Ω _ μ hpos A
  classical
  have hcd : ∀ f : ∀ i : PEmpty, Ω i, cdsq A f = 0 := by
    intro f
    have hsub : sqnorm '' Vset A f ⊆ {0} := by
      rintro q ⟨p, hp, rfl⟩
      simp [sqnorm]
    refine le_antisymm ?_ cdsq_nonneg
    by_cases h : (sqnorm '' Vset A f).Nonempty
    · obtain ⟨q, hq⟩ := h
      have hq0 : q = 0 := by simpa using hsub hq
      calc cdsq A f ≤ q := csInf_le (bddBelow_sqnorm_Vset A f) hq
        _ = 0 := hq0
    · have hge : sqnorm '' Vset A f = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [cdsq, hge, Real.sInf_empty]
  have hexp : (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4)) = 1 := by
    rw [FinProb.exp]
    simp [hcd, FinProb.wt_sum]
  rw [hexp, mul_one]
  exact FinProb.prob_le_one _ _
end Base
section Combine
lemma rpow_combine {b c ju iv lam : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hju : 0 ≤ ju) (hiv : 0 ≤ iv) :
    (c * ju) ^ lam * ((b * iv) ^ (1 - lam)) * ((b / c) ^ lam)
      = b * (ju ^ lam * iv ^ (1 - lam)) := by
  rw [Real.mul_rpow (le_of_lt hc) hju, Real.mul_rpow (le_of_lt hb) hiv,
      Real.div_rpow (le_of_lt hb) (le_of_lt hc)]
  have h1 : (b : ℝ) ^ (1 - lam) * b ^ lam = b := by
    rw [← Real.rpow_add hb]
    ring_nf
    rw [Real.rpow_one]
  have h2 : c ^ lam / c ^ lam = 1 := by
    rw [div_self (ne_of_gt (Real.rpow_pos_of_pos hc lam))]
  have expand : c ^ lam * ju ^ lam * (b ^ (1 - lam) * iv ^ (1 - lam)) * (b ^ lam / c ^ lam)
      = (ju ^ lam * iv ^ (1 - lam)) * (b ^ (1 - lam) * b ^ lam) * (c ^ lam / c ^ lam) := by
    ring
  rw [expand, h2, h1, mul_one]
  ring
end Combine
universe u v
section Step
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma glue_self {Ω : Option α → Type*} [∀ o, Fintype (Ω o)] (y : ∀ o, Ω o) :
    glue (y none) (fun a => y (some a)) = y := by
  funext o; cases o <;> rfl
theorem engine_option {α : Type u} [Fintype α] [DecidableEq α]
    (hα : Engine.{u, v} α) : Engine.{u, v} (Option α) := by
  intro Ω _ μ hpos A
  classical
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · rw [hA, FinProb.prob_empty]
    simp
  · set K : Ω none → Set (∀ a : α, Ω (some a)) := fun ω => {x | glue ω x ∈ A} with hK
    set B : Set (∀ a : α, Ω (some a)) := {x | ∃ ω : Ω none, glue ω x ∈ A} with hB
    set P' : FinProb (∀ a : α, Ω (some a)) := FinProb.pi (fun a => μ (some a)) with hP'
    have hP'full : ∀ x, 0 < P'.wt x := by
      intro x
      rw [hP', FinProb.pi_wt]
      exact Finset.prod_pos fun a _ => hpos (some a) (x a)
    have hBne : B.Nonempty := by
      obtain ⟨y, hy⟩ := hA
      refine ⟨fun a => y (some a), ?_⟩
      rw [hB]
      exact ⟨y none, by rw [glue_self]; exact hy⟩
    have hBpos : 0 < P'.prob B := prob_pos_of_fullSupport P' hP'full hBne
    have hα' := hα (fun a : α => Ω (some a)) (fun a => μ (some a))
      (fun a x => hpos (some a) x)
    have hprobA : (FinProb.pi μ).prob A = ∑ ω : Ω none, (μ none).wt ω * P'.prob (K ω) := by
      rw [Work.Deep.Reed.Prob.Certified.pi_prob_option (Ω := Ω) μ A, ← hP']
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
    have hexpA : (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4))
        = ∑ ω : Ω none, (μ none).wt ω *
            P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4)) := by
      have h := Work.Deep.Reed.Prob.Certified.pi_exp_option (Ω := Ω) μ
        (fun f => Real.exp (cdsq A f / 4))
      rw [h, ← hP']
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
    have hper : ∀ ω : Ω none, P'.prob B * P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
        ≤ 2 - P'.prob (K ω) / P'.prob B := by
      intro ω
      by_cases hKne : (K ω).Nonempty
      · have hKpos : 0 < P'.prob (K ω) := prob_pos_of_fullSupport P' hP'full hKne
        have hsub : K ω ⊆ B := by
          intro x hx
          rw [hK] at hx
          rw [hB]
          exact ⟨ω, hx⟩
        have hle1 : P'.prob (K ω) / P'.prob B ≤ 1 := by
          rw [div_le_one hBpos]
          exact FinProb.prob_mono P' hsub
        have hratpos : 0 < P'.prob (K ω) / P'.prob B := div_pos hKpos hBpos
        obtain ⟨lam, hlam0, hlam1, hjs⟩ :=
          Work.Deep.Reed.Prob.Certified.js_lambda (r := P'.prob (K ω) / P'.prob B) hratpos hle1
        have hslice : ∀ x : ∀ a, Ω (some a),
            cdsq A (glue ω x) ≤ lam * cdsq (K ω) x + (1 - lam) * cdsq B x + (1 - lam) ^ 2 := by
          intro x
          refine cdsq_option_le (A := A) (ω := ω) (x := x) ?_ hlam0 hlam1
          rw [hK] at hKne
          exact Uset_nonempty hKne
        have hpoint : ∀ x : ∀ a, Ω (some a),
            Real.exp (cdsq A (glue ω x) / 4)
              ≤ Real.exp ((1 - lam) ^ 2 / 4) * (Real.exp (cdsq (K ω) x / 4)) ^ lam
                  * (Real.exp (cdsq B x / 4)) ^ (1 - lam) := by
          intro x
          have h1 : Real.exp (cdsq A (glue ω x) / 4)
              ≤ Real.exp ((lam * cdsq (K ω) x + (1 - lam) * cdsq B x + (1 - lam) ^ 2) / 4) := by
            apply Real.exp_le_exp.mpr
            linarith [hslice x]
          have h2 : Real.exp ((lam * cdsq (K ω) x + (1 - lam) * cdsq B x + (1 - lam) ^ 2) / 4)
              = Real.exp ((1 - lam) ^ 2 / 4) * (Real.exp (cdsq (K ω) x / 4)) ^ lam
                  * (Real.exp (cdsq B x / 4)) ^ (1 - lam) := by
            rw [show (lam * cdsq (K ω) x + (1 - lam) * cdsq B x + (1 - lam) ^ 2) / 4
                = (1 - lam) ^ 2 / 4 + (cdsq (K ω) x / 4) * lam
                    + (cdsq B x / 4) * (1 - lam) from by ring]
            rw [Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_mul]
          exact h1.trans (le_of_eq h2)
        have hIle : P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ Real.exp ((1 - lam) ^ 2 / 4) *
              P'.exp (fun x => (Real.exp (cdsq (K ω) x / 4)) ^ lam
                * (Real.exp (cdsq B x / 4)) ^ (1 - lam)) := by
          rw [FinProb.exp, FinProb.exp, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          calc P'.wt x * Real.exp (cdsq A (glue ω x) / 4)
              ≤ P'.wt x * (Real.exp ((1 - lam) ^ 2 / 4) * (Real.exp (cdsq (K ω) x / 4)) ^ lam
                  * (Real.exp (cdsq B x / 4)) ^ (1 - lam)) :=
                mul_le_mul_of_nonneg_left (hpoint x) (le_of_lt (hP'full x))
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P'.wt x * ((Real.exp (cdsq (K ω) x / 4)) ^ lam
                  * (Real.exp (cdsq B x / 4)) ^ (1 - lam))) := by ring
        have hholder := Work.Deep.Reed.Prob.Certified.exp_rpow_mul_le P'
          (u := fun x : ∀ a, Ω (some a) => Real.exp (cdsq (K ω) x / 4))
          (v := fun x : ∀ a, Ω (some a) => Real.exp (cdsq B x / 4))
          (fun x => le_of_lt (Real.exp_pos _)) (fun x => le_of_lt (Real.exp_pos _)) hlam0 hlam1
        have hIle2 : P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ Real.exp ((1 - lam) ^ 2 / 4)
              * (P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
              * (P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam) := by
          refine hIle.trans ?_
          calc Real.exp ((1 - lam) ^ 2 / 4) *
                P'.exp (fun x => (Real.exp (cdsq (K ω) x / 4)) ^ lam
                  * (Real.exp (cdsq B x / 4)) ^ (1 - lam))
              ≤ Real.exp ((1 - lam) ^ 2 / 4) *
                ((P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
                  * (P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam)) :=
                mul_le_mul_of_nonneg_left hholder (le_of_lt (Real.exp_pos _))
            _ = _ := by ring
        have hIH1 : P'.prob (K ω) * P'.exp (fun x => Real.exp (cdsq (K ω) x / 4)) ≤ 1 := by
          simpa [hP'] using hα' (K ω)
        have hIH2 : P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4)) ≤ 1 := by
          simpa [hP'] using hα' B
        have hJu : 0 ≤ P'.exp (fun x => Real.exp (cdsq (K ω) x / 4)) :=
          FinProb.exp_nonneg P' (fun x => le_of_lt (Real.exp_pos _))
        have hIv : 0 ≤ P'.exp (fun x => Real.exp (cdsq B x / 4)) :=
          FinProb.exp_nonneg P' (fun x => le_of_lt (Real.exp_pos _))
        have hcombine : P'.prob B * P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ Real.exp ((1 - lam) ^ 2 / 4) * (P'.prob B / P'.prob (K ω)) ^ lam := by
          calc P'.prob B * P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
              ≤ P'.prob B * (Real.exp ((1 - lam) ^ 2 / 4)
                  * (P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
                  * (P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam)) :=
                mul_le_mul_of_nonneg_left hIle2 (le_of_lt hBpos)
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P'.prob B
                  * (P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
                  * (P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam)) := by ring
            _ = Real.exp ((1 - lam) ^ 2 / 4) *
                ((P'.prob (K ω) * P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
                  * (P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam)
                  * (P'.prob B / P'.prob (K ω)) ^ lam) := by
                rw [rpow_combine hBpos hKpos hJu hIv]
                ring
            _ ≤ Real.exp ((1 - lam) ^ 2 / 4)
                  * (1 ^ lam * 1 ^ (1 - lam) * (P'.prob B / P'.prob (K ω)) ^ lam) := by
                refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
                have h1 : (P'.prob (K ω) * P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam ≤ 1 :=
                  Real.rpow_le_one (mul_nonneg (le_of_lt hKpos) hJu) hIH1 hlam0
                have h2 : (P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam) ≤ 1 :=
                  Real.rpow_le_one (mul_nonneg (le_of_lt hBpos) hIv) hIH2 (by linarith)
                have hB' : (0:ℝ) ≤ (P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam) :=
                  Real.rpow_nonneg (mul_nonneg (le_of_lt hBpos) hIv) (1 - lam)
                have h3 : (0:ℝ) ≤ (P'.prob B / P'.prob (K ω)) ^ lam :=
                  Real.rpow_nonneg (by positivity) lam
                calc (P'.prob (K ω) * P'.exp (fun x => Real.exp (cdsq (K ω) x / 4))) ^ lam
                      * (P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4))) ^ (1 - lam)
                      * (P'.prob B / P'.prob (K ω)) ^ lam
                    ≤ (1 * 1) * (P'.prob B / P'.prob (K ω)) ^ lam :=
                      mul_le_mul (mul_le_mul h1 h2 hB' (by norm_num)) le_rfl h3 (by norm_num)
                    _ = 1 ^ lam * 1 ^ (1 - lam) * (P'.prob B / P'.prob (K ω)) ^ lam := by
                      rw [Real.one_rpow, Real.one_rpow]
            _ = Real.exp ((1 - lam) ^ 2 / 4) * (P'.prob B / P'.prob (K ω)) ^ lam := by
                rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul]
        have hrpow : (P'.prob B / P'.prob (K ω)) ^ lam
            = (P'.prob (K ω) / P'.prob B) ^ (-lam) := by
          rw [Real.div_rpow (le_of_lt hBpos) (le_of_lt hKpos),
            Real.div_rpow (le_of_lt hKpos) (le_of_lt hBpos),
            Real.rpow_neg (le_of_lt hKpos) lam, Real.rpow_neg (le_of_lt hBpos) lam]
          field_simp
        calc P'.prob B * P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ Real.exp ((1 - lam) ^ 2 / 4) * (P'.prob B / P'.prob (K ω)) ^ lam := hcombine
          _ = Real.exp ((1 - lam) ^ 2 / 4) * (P'.prob (K ω) / P'.prob B) ^ (-lam) := by rw [hrpow]
          _ ≤ 2 - P'.prob (K ω) / P'.prob B := hjs
      · have hKempty : K ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
        have hπ0 : P'.prob (K ω) = 0 := by rw [hKempty, FinProb.prob_empty]
        have hIle : P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ Real.exp (1/4) * P'.exp (fun x => Real.exp (cdsq B x / 4)) := by
          rw [FinProb.exp, FinProb.exp, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have hs := cdsq_option_le_succ (A := A) (ω := ω) (x := x)
            (by rw [← hB]; exact Uset_nonempty hBne)
          have hpt : Real.exp (cdsq A (glue ω x) / 4) ≤ Real.exp (1/4) * Real.exp (cdsq B x / 4) := by
            have h1 : Real.exp (cdsq A (glue ω x) / 4) ≤ Real.exp ((cdsq B x + 1) / 4) := by
              apply Real.exp_le_exp.mpr
              linarith [hs]
            refine h1.trans (le_of_eq ?_)
            rw [show (cdsq B x + 1) / 4 = 1/4 + cdsq B x / 4 from by ring, Real.exp_add]
          calc P'.wt x * Real.exp (cdsq A (glue ω x) / 4)
              ≤ P'.wt x * (Real.exp (1/4) * Real.exp (cdsq B x / 4)) :=
                mul_le_mul_of_nonneg_left hpt (le_of_lt (hP'full x))
            _ = Real.exp (1/4) * (P'.wt x * Real.exp (cdsq B x / 4)) := by ring
        have hIH2 : P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4)) ≤ 1 := by
          simpa [hP'] using hα' B
        calc P'.prob B * P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4))
            ≤ P'.prob B * (Real.exp (1/4) * P'.exp (fun x => Real.exp (cdsq B x / 4))) :=
              mul_le_mul_of_nonneg_left hIle (le_of_lt hBpos)
          _ = Real.exp (1/4) * (P'.prob B * P'.exp (fun x => Real.exp (cdsq B x / 4))) := by ring
          _ ≤ Real.exp (1/4) * 1 := mul_le_mul_of_nonneg_left hIH2 (le_of_lt (Real.exp_pos _))
          _ ≤ 2 - P'.prob (K ω) / P'.prob B := by
              rw [mul_one, hπ0, zero_div, sub_zero]
              linarith [exp_quarter_lt_two]
    rw [hexpA]
    refine Work.Deep.Reed.Prob.Certified.assembly_sum (fun ω : Ω none => (μ none).wt ω)
      (fun ω => P'.prob (K ω))
      (fun ω => P'.exp (fun x => Real.exp (cdsq A (glue ω x) / 4)))
      (P'.prob B) ((FinProb.pi μ).prob A)
      (fun ω => (μ none).wt_nonneg ω) (μ none).wt_sum hBpos
      (FinProb.prob_nonneg _ _) (le_of_eq hprobA) hper
end Step
section All
theorem engine_all_aux : ∀ n : ℕ, ∀ (α : Type u) [Fintype α] [DecidableEq α],
    Fintype.card α = n → Engine.{u, v} α := by
  intro n
  induction n with
  | zero =>
      intro α _ _ hcard
      haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      exact Work.Deep.Reed.Prob.Certified.engine_equiv (Equiv.equivPEmpty α).symm engine_pempty.{u, v}
  | succ n ih =>
      intro α _ _ hcard
      have hpos : 0 < Fintype.card α := by rw [hcard]; exact Nat.succ_pos n
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
      have hcard' : Fintype.card {y : α // y ≠ x} = n := by
        have h1 : Fintype.card (Option {y : α // y ≠ x}) = n + 1 := by
          rw [Fintype.card_congr (Equiv.optionSubtypeNe x), hcard]
        rw [Fintype.card_option] at h1
        omega
      have hα' : Engine.{u, v} {y : α // y ≠ x} := ih _ hcard'
      have hopt : Engine.{u, v} (Option {y : α // y ≠ x}) := engine_option hα'
      exact Work.Deep.Reed.Prob.Certified.engine_equiv (Equiv.optionSubtypeNe x) hopt
theorem engine_all (ι : Type u) [Fintype ι] [DecidableEq ι] : Engine.{u, v} ι :=
  engine_all_aux (Fintype.card ι) ι rfl
end All
end Work.Deep.Reed.Prob
end
section
open scoped BigOperators
namespace Work.Deep.Reed.Prob
section Tail
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
theorem engine_tail (μ : ∀ i, FinProb (Ω i)) {A : Set (∀ i, Ω i)} {u : ℝ}
    (hE : (FinProb.pi μ).prob A *
      (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4)) ≤ 1) (hu : 0 ≤ u) :
    (FinProb.pi μ).prob A * (FinProb.pi μ).prob {f | u ≤ cd A f} ≤ Real.exp (-(u ^ 2) / 4) := by
  classical
  have hpt : ∀ f : ∀ i, Ω i,
      Real.exp (u ^ 2 / 4) * (if u ≤ cd A f then (1 : ℝ) else 0)
        ≤ Real.exp (cdsq A f / 4) := by
    intro f
    by_cases hf : u ≤ cd A f
    · rw [if_pos hf, mul_one]
      apply Real.exp_le_exp.mpr
      have hs := Real.sq_sqrt (cdsq_nonneg (A := A) (x := f))
      have hcd : cd A f = Real.sqrt (cdsq A f) := rfl
      rw [hcd] at hf
      nlinarith [hf, Real.sqrt_nonneg (cdsq A f), hs]
    · rw [if_neg hf, mul_zero]
      exact le_of_lt (Real.exp_pos _)
  have hone : Real.exp (u ^ 2 / 4) * (FinProb.pi μ).prob {f | u ≤ cd A f}
      ≤ (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4)) := by
    rw [FinProb.prob, FinProb.exp, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hf : f ∈ {f : ∀ i, Ω i | u ≤ cd A f}
    · have hvu : u ≤ cd A f := hf
      have h := hpt f
      rw [if_pos hvu, mul_one] at h
      rw [if_pos hf]
      calc Real.exp (u ^ 2 / 4) * (FinProb.pi μ).wt f
          ≤ Real.exp (cdsq A f / 4) * (FinProb.pi μ).wt f :=
            mul_le_mul_of_nonneg_right h ((FinProb.pi μ).wt_nonneg f)
        _ = (FinProb.pi μ).wt f * Real.exp (cdsq A f / 4) := by ring
    · rw [if_neg hf, mul_zero]
      exact mul_nonneg ((FinProb.pi μ).wt_nonneg f) (Real.exp_pos _).le
  have h2 : Real.exp (u ^ 2 / 4) *
      ((FinProb.pi μ).prob A * (FinProb.pi μ).prob {f | u ≤ cd A f}) ≤ 1 := by
    have h3 : (FinProb.pi μ).prob A * (Real.exp (u ^ 2 / 4) *
        (FinProb.pi μ).prob {f | u ≤ cd A f})
        ≤ (FinProb.pi μ).prob A * (FinProb.pi μ).exp (fun f => Real.exp (cdsq A f / 4)) :=
      mul_le_mul_of_nonneg_left hone (FinProb.prob_nonneg _ _)
    linarith [hE, h3]
  have hpos : 0 < Real.exp (u ^ 2 / 4) := Real.exp_pos _
  have h2' : (FinProb.pi μ).prob A * (FinProb.pi μ).prob {f | u ≤ cd A f}
      * Real.exp (u ^ 2 / 4) ≤ 1 := by
    rw [mul_comm ((FinProb.pi μ).prob A * (FinProb.pi μ).prob {f | u ≤ cd A f})]
    exact h2
  calc (FinProb.pi μ).prob A * (FinProb.pi μ).prob {f | u ≤ cd A f}
      ≤ 1 / Real.exp (u ^ 2 / 4) := (le_div_iff₀ hpos).mpr h2'
    _ = Real.exp (-(u ^ 2) / 4) := by
        rw [one_div, ← Real.exp_neg]
        congr 1
        ring
end Tail
section Lipschitz
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
end Lipschitz
end Work.Deep.Reed.Prob
end
section
open scoped BigOperators
namespace Work.Deep.Conc.BruhnJoos
theorem talagrand_two_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → Type*} [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)] (hne : ∀ i, Nonempty (π i))
    (A B : Set (∀ i, π i)) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ∀ ω ∈ B, ∃ α : ι → ℝ, (∑ i, α i ^ 2) = 1 ∧ (∀ i, 0 ≤ α i) ∧
      ∀ ω' ∈ A, τ ≤ ∑ i, α i * (if ω i ≠ ω' i then (1 : ℝ) else 0)) :
    Work.Deep.Conc.prob A * Work.Deep.Conc.prob B ≤ Real.exp (- τ ^ 2 / 4) := by
  classical
  by_cases hAne : A.Nonempty
  · haveI : ∀ i, Nonempty (π i) := hne
    have hfull : ∀ (i : ι) (x : π i), 0 < (Work.Deep.Reed.FinProb.uniform (π i)).wt x := by
      intro i x
      show 0 < ((Fintype.card (π i) : ℝ))⁻¹
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hEng : (Work.Deep.Reed.FinProb.pi (fun i => Work.Deep.Reed.FinProb.uniform (π i))).prob A *
        (Work.Deep.Reed.FinProb.pi (fun i => Work.Deep.Reed.FinProb.uniform (π i))).exp
          (fun f => Real.exp (Work.Deep.Reed.Prob.cdsq A f / 4)) ≤ 1 :=
      Work.Deep.Reed.Prob.engine_all ι π (fun i => Work.Deep.Reed.FinProb.uniform (π i)) hfull A
    have htail := Work.Deep.Reed.Prob.engine_tail (Ω := π)
      (fun i => Work.Deep.Reed.FinProb.uniform (π i)) (A := A) (u := τ) hEng hτ
    have hBsub : B ⊆ {f : ∀ i, π i | τ ≤ Work.Deep.Reed.Prob.cd A f} := by
      intro ω hω
      obtain ⟨α, hαsq, hαnn, hα⟩ := h ω hω
      have hwit : τ ^ 2 ≤ Work.Deep.Reed.Prob.sqnorm α * Work.Deep.Reed.Prob.cdsq A ω :=
        Work.Deep.Reed.Prob.cdsq_ge_of_witness (A := A) (x := ω) (a := α) hαnn hAne (D := τ) hτ
          (fun y hy => by
            refine le_trans (hα y hy) (Finset.sum_le_sum fun i _ => ?_)
            by_cases hne : ω i = y i
            · rw [if_neg (by intro hh; exact hh hne), Work.Deep.Reed.Prob.disag_eq_zero.mpr hne]
            · rw [if_pos hne, Work.Deep.Reed.Prob.disag_eq_one.mpr hne])
      have hsq : Work.Deep.Reed.Prob.sqnorm α = 1 := by
        rw [Work.Deep.Reed.Prob.sqnorm]; exact hαsq
      have hcdsq : τ ^ 2 ≤ Work.Deep.Reed.Prob.cdsq A ω := by
        rw [hsq, one_mul] at hwit; exact hwit
      show τ ≤ Work.Deep.Reed.Prob.cd A ω
      show τ ≤ Real.sqrt (Work.Deep.Reed.Prob.cdsq A ω)
      rw [← Real.sqrt_sq hτ]
      exact Real.sqrt_le_sqrt hcdsq
    have hmono : Work.Deep.Conc.prob B
        ≤ Work.Deep.Conc.prob {f : ∀ i, π i | τ ≤ Work.Deep.Reed.Prob.cd A f} :=
      Work.Deep.Conc.prob_mono hBsub
    have hAconv : (Work.Deep.Reed.FinProb.pi (fun i => Work.Deep.Reed.FinProb.uniform (π i))).prob A
        = Work.Deep.Conc.prob A := pi_uniform_prob_eq hne A
    have hSconv : (Work.Deep.Reed.FinProb.pi (fun i => Work.Deep.Reed.FinProb.uniform (π i))).prob
        {f : ∀ i, π i | τ ≤ Work.Deep.Reed.Prob.cd A f}
        = Work.Deep.Conc.prob {f : ∀ i, π i | τ ≤ Work.Deep.Reed.Prob.cd A f} :=
      pi_uniform_prob_eq hne _
    rw [hAconv, hSconv] at htail
    calc Work.Deep.Conc.prob A * Work.Deep.Conc.prob B
        ≤ Work.Deep.Conc.prob A *
            Work.Deep.Conc.prob {f : ∀ i, π i | τ ≤ Work.Deep.Reed.Prob.cd A f} :=
          mul_le_mul_of_nonneg_left hmono (Work.Deep.Conc.prob_nonneg A)
      _ ≤ Real.exp (-(τ ^ 2) / 4) := htail
  · have hAe : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    rw [hAe, Work.Deep.Conc.prob_empty, zero_mul]
    exact (Real.exp_pos _).le
end Work.Deep.Conc.BruhnJoos
end
section
open scoped BigOperators
open Finset
namespace Work.Deep.Conc.BruhnJoos
open Work.Deep.Conc
private lemma unit_witness {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset ι}
    (hI : I.Nonempty) :
    (∑ i : ι, (if i ∈ I then 1 / Real.sqrt (I.card : ℝ) else 0) ^ 2) = 1 := by
  have hIcardpos : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hpt : ∀ i : ι, (if i ∈ I then 1 / Real.sqrt (I.card : ℝ) else 0) ^ 2
      = if i ∈ I then (1 / Real.sqrt (I.card : ℝ)) ^ 2 else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => hpt i),
    show (∑ i : ι, if i ∈ I then (1 / Real.sqrt (I.card : ℝ)) ^ 2 else 0)
      = ∑ _i ∈ I, (1 / Real.sqrt (I.card : ℝ)) ^ 2 by
      rw [← Finset.sum_filter]; simp,
    Finset.sum_const, nsmul_eq_mul]
  rw [div_pow, one_pow, Real.sq_sqrt hIcardpos.le]
  field_simp
private lemma witness_mul_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (c : ι → ℝ) :
    (∑ i ∈ I, c i) / Real.sqrt (I.card : ℝ)
      = ∑ i : ι, (if i ∈ I then 1 / Real.sqrt (I.card : ℝ) else 0) * c i := by
  rw [Finset.sum_div]
  rw [show (∑ i ∈ I, c i / Real.sqrt (I.card : ℝ))
      = ∑ i : ι, if i ∈ I then c i / Real.sqrt (I.card : ℝ) else 0 by
    rw [← Finset.sum_filter]; simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I <;> simp [hi, div_eq_mul_inv, mul_comm, mul_left_comm]
private theorem talagrand_certified_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → Type*}
    [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)] (hne : ∀ i, Nonempty (π i))
    (A B : Set (∀ i, π i)) (hAne : A.Nonempty) (r : ℝ) (hr : 0 ≤ r) (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ ω ∈ B, ∃ I : Finset ι, I.card ≤ s ∧
        ∀ ω' ∈ A, r ≤ ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0)) :
    Work.Deep.Conc.prob A * Work.Deep.Conc.prob B ≤ Real.exp (- r ^ 2 / (4 * (s : ℝ))) := by
  classical
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsqrtpos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hspos
  have hprob1 : Work.Deep.Conc.prob A * Work.Deep.Conc.prob B ≤ 1 :=
    mul_le_one₀ (Work.Deep.Conc.prob_le_one A (Fintype.card_pos))
      (Work.Deep.Conc.prob_nonneg B) (Work.Deep.Conc.prob_le_one B (Fintype.card_pos))
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · rw [← hr0]
    simpa using hprob1
  · have hwit : ∀ ω ∈ B, ∃ α : ι → ℝ, (∑ i, α i ^ 2) = 1 ∧ (∀ i, 0 ≤ α i) ∧
        ∀ ω' ∈ A, r / Real.sqrt (s : ℝ) ≤ ∑ i, α i * (if ω i ≠ ω' i then (1 : ℝ) else 0) := by
      intro ω hω
      obtain ⟨I, hIcard, hI⟩ := h ω hω
      obtain ⟨ω', hω'⟩ := hAne
      have hIne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h1 := hI ω' hω'
        rw [hemp] at h1
        simp only [Finset.sum_empty] at h1
        linarith
      have hIcardpos : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hIne
      have hsqrtIpos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.mpr hIcardpos
      refine ⟨fun i => if i ∈ I then 1 / Real.sqrt (I.card : ℝ) else 0,
        unit_witness hIne, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ I <;> simp [hi]
      · intro ω' hω'
        have hcount : r ≤ ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0) := hI ω' hω'
        have hcountnn : 0 ≤ ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun i _ => by split <;> norm_num
        calc r / Real.sqrt (s : ℝ)
            ≤ (∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0)) / Real.sqrt (s : ℝ) :=
              div_le_div_of_nonneg_right hcount hsqrtpos.le
          _ ≤ (∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0)) / Real.sqrt (I.card : ℝ) := by
              rw [div_le_div_iff₀ hsqrtpos hsqrtIpos]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hIcard))
                hcountnn
          _ = _ := witness_mul_sum I _
    have hfin := talagrand_two_set hne A B (r / Real.sqrt (s : ℝ))
      (div_nonneg hr hsqrtpos.le) hwit
    have hrw : -(r / Real.sqrt (s : ℝ)) ^ 2 / 4 = - r ^ 2 / (4 * (s : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hspos.le]
      ring
    rwa [hrw] at hfin
theorem talagrand_certified {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → Type*}
    [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)] (hne : ∀ i, Nonempty (π i))
    (A B : Set (∀ i, π i)) (r : ℝ) (hr : 0 ≤ r) (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ ω ∈ B, ∃ I : Finset ι, I.card ≤ s ∧
        ∀ ω' ∈ A, r ≤ ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0)) :
    Work.Deep.Conc.prob A * Work.Deep.Conc.prob B ≤ Real.exp (- r ^ 2 / (4 * (s : ℝ))) := by
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · rw [hAe, Work.Deep.Conc.prob_empty, zero_mul]
    exact (Real.exp_pos _).le
  · exact talagrand_certified_aux hne A B hAne r hr s hs h
end Work.Deep.Conc.BruhnJoos
end
section
namespace Work.Deep.Conc.BruhnJoos
open scoped BigOperators
lemma le_mul_sum_aux {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {y : ℝ} (hy0 : 0 ≤ y)
    (hyn : y < (n : ℝ) * δ) (v : ℕ → ℝ) (hv0 : ∀ k : ℕ, 0 ≤ v k)
    (hv1 : ∀ k : ℕ, (k : ℝ) * δ ≤ y → v k = 1) :
    y ≤ δ * ∑ k ∈ Finset.range n, v k := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hyn
    linarith
  | succ n ih =>
    rcases lt_or_ge y ((n : ℝ) * δ) with h | h
    ·
      have hle : y ≤ δ * ∑ k ∈ Finset.range n, v k := ih h
      have hmono : (∑ k ∈ Finset.range n, v k) ≤ (∑ k ∈ Finset.range (n + 1), v k) := by
        rw [Finset.sum_range_succ]
        linarith [hv0 n]
      calc y ≤ δ * ∑ k ∈ Finset.range n, v k := hle
        _ ≤ δ * ∑ k ∈ Finset.range (n + 1), v k :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt hδ)
    ·
      have hall : ∀ k ∈ Finset.range (n + 1), v k = 1 := by
        intro k hk
        refine hv1 k ?_
        have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hk)
        exact (mul_le_mul_of_nonneg_right hk' (le_of_lt hδ)).trans h
      have hsum : ∑ k ∈ Finset.range (n + 1), v k = ((n : ℝ) + 1) := by
        have h2 : ∑ k ∈ Finset.range (n + 1), v k = ∑ k ∈ Finset.range (n + 1), 1 :=
          Finset.sum_congr rfl fun k hk => hall k hk
        rw [h2]
        simp
      rw [hsum, mul_comm δ ((n : ℝ) + 1)]
      simp only [Nat.cast_succ] at hyn
      exact le_of_lt hyn
theorem expect_le_grid {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) {L δ : ℝ}
    {n : ℕ} (hδ : 0 < δ) (hL : 0 < L) (hY0 : ∀ ω, 0 ≤ Y ω) (hYL : ∀ ω, Y ω ≤ L)
    (hn : L < (n : ℝ) * δ) :
    Work.Deep.Conc.expect Y ≤ δ * ∑ k ∈ Finset.range n,
      Work.Deep.Conc.prob {ω | (k : ℝ) * δ ≤ Y ω} := by
  have hpt : ∀ ω, Y ω ≤ δ * ∑ k ∈ Finset.range n,
      ({ω' | (k : ℝ) * δ ≤ Y ω'} : Set Ω).indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    refine le_mul_sum_aux hδ (hY0 ω) (lt_of_le_of_lt (hYL ω) hn)
      (fun k => ({ω' | (k : ℝ) * δ ≤ Y ω'} : Set Ω).indicator (fun _ => (1:ℝ)) ω) ?_ ?_
    · intro k
      exact Work.Deep.Conc.indicator_one_nonneg _ ω
    · intro k hk
      have hmem : ω ∈ {ω' : Ω | (k : ℝ) * δ ≤ Y ω'} := hk
      exact Set.indicator_of_mem hmem (fun _ => (1:ℝ))
  have h1 := Work.Deep.Conc.expect_mono' (f := Y)
    (g := fun ω => δ * ∑ k ∈ Finset.range n,
      ({ω' | (k : ℝ) * δ ≤ Y ω'} : Set Ω).indicator (fun _ => (1:ℝ)) ω) hpt
  rw [Work.Deep.Conc.expect_const_mul, Work.Deep.Conc.expect_sum] at h1
  exact h1
end Work.Deep.Conc.BruhnJoos
end
section
namespace Work.Deep.Conc.BruhnJoos
open Work.Deep.Conc
theorem exists_median {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    ∃ m ∈ Set.range X,
      (1 / 2 : ℝ) ≤ Work.Deep.Conc.prob {ω | X ω ≤ m} ∧
      (1 / 2 : ℝ) ≤ Work.Deep.Conc.prob {ω | m ≤ X ω} := by
  classical
  obtain ⟨S, hXS, hSrange, hSne⟩ :
      ∃ S : Finset ℝ, (∀ ω : Ω, X ω ∈ S) ∧ (∀ x ∈ S, x ∈ Set.range X) ∧ S.Nonempty := by
    refine ⟨Finset.image X Finset.univ,
      fun ω => Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨ω, -, hω⟩ := Finset.mem_image.mp hx
      exact ⟨ω, hω⟩
    · obtain ⟨ω⟩ : Nonempty Ω := ‹Nonempty Ω›
      exact ⟨X ω, Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩⟩
  obtain ⟨M, hMS, hMle⟩ : ∃ M ∈ S, ∀ x ∈ S, x ≤ M :=
    ⟨S.max' hSne, Finset.max'_mem S hSne, fun x hx => Finset.le_max' S x hx⟩
  obtain ⟨A, hAiff, hAne⟩ :
      ∃ A : Finset ℝ, (∀ x, x ∈ A ↔ (x ∈ S ∧ (1 / 2 : ℝ) ≤ prob {ω | X ω ≤ x})) ∧ A.Nonempty := by
    refine ⟨S.filter (fun x => (1 / 2 : ℝ) ≤ prob {ω | X ω ≤ x}), fun x => Finset.mem_filter, ?_⟩
    refine ⟨M, Finset.mem_filter.mpr ⟨hMS, ?_⟩⟩
    have hUni : {ω : Ω | X ω ≤ M} = Set.univ := by
      ext ω
      exact iff_of_true (hMle (X ω) (hXS ω)) trivial
    rw [hUni, prob_univ]
    norm_num
  obtain ⟨m, hmA, hAmin⟩ : ∃ m ∈ A, ∀ x ∈ A, m ≤ x :=
    ⟨A.min' hAne, Finset.min'_mem A hAne, fun x hx => Finset.min'_le A x hx⟩
  refine ⟨m, hSrange m ((hAiff m).mp hmA).1, ((hAiff m).mp hmA).2, ?_⟩
  by_contra hcontra
  simp only [not_le] at hcontra
  have hset : {ω : Ω | X ω < m} = {ω : Ω | m ≤ X ω}ᶜ := by
    ext ω
    simp [not_le]
  have hcomp : prob {ω : Ω | X ω < m} = 1 - prob {ω : Ω | m ≤ X ω} := by
    rw [hset, prob_compl]
  have hlt : (1 / 2 : ℝ) < prob {ω | X ω < m} := by
    rw [hcomp]; linarith
  rcases Set.eq_empty_or_nonempty {ω : Ω | X ω < m} with hE | ⟨ω₁, hω₁⟩
  ·
    rw [hE, prob_empty] at hlt
    linarith
  ·
    obtain ⟨m', hm'S, hm'm, hm'max⟩ := Finset.exists_next_left (s := S) ⟨X ω₁, hXS ω₁, hω₁⟩
    have hsub : {ω : Ω | X ω < m} ⊆ {ω : Ω | X ω ≤ m'} := fun ω hω => hm'max (X ω) (hXS ω) hω
    have hge : (1 / 2 : ℝ) ≤ prob {ω | X ω ≤ m'} :=
      (le_of_lt hlt).trans (prob_mono hsub)
    have hm'A : m' ∈ A := (hAiff m').mpr ⟨hm'S, hge⟩
    linarith [hAmin m' hm'A]
end Work.Deep.Conc.BruhnJoos
end
section
namespace Work.Deep.Conc.BruhnJoos
open scoped BigOperators
private theorem exp_nat_mul (x : ℝ) (n : ℕ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((↑(n + 1) : ℝ) * x) = (n : ℝ) * x + x := by push_cast; ring
    rw [h, Real.exp_add, ih, pow_succ]
private theorem exp_one_ge : (12 / 5 : ℝ) ≤ Real.exp 1 := by
  have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    have := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith
  have h4 : Real.exp 1 = Real.exp (1 / 4) ^ 4 := by
    rw [show (1 : ℝ) = 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 by norm_num]
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    ring_nf
  rw [h4]
  have hpow : (5 / 4 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h14 4
  have hnum : (5 / 4 : ℝ) ^ 4 = 625 / 256 := by norm_num
  rw [hnum] at hpow
  linarith
private theorem exp_two_ge : (4 : ℝ) ≤ Real.exp 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_ge]
  have hsplit : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [hsplit]
  have t1 : (2 : ℝ) * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
  have t2 : (2 : ℝ) * 2 ≤ (2 : ℝ) * Real.exp 1 :=
    mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  linarith
private theorem exp_neg_one_le : Real.exp (-(1 : ℝ)) ≤ 5 / 12 := by
  have hprod : Real.exp 1 * Real.exp (-(1 : ℝ)) = 1 := by
    rw [← Real.exp_add, show (1 : ℝ) + -(1 : ℝ) = 0 by norm_num, Real.exp_zero]
  have hne : (0 : ℝ) ≤ Real.exp (-(1 : ℝ)) := (Real.exp_pos _).le
  have t : (12 / 5 : ℝ) * Real.exp (-(1 : ℝ)) ≤ Real.exp 1 * Real.exp (-(1 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith [exp_one_ge]) hne
  rw [hprod] at t
  linarith
private theorem exp_neg_two_le : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
  have hprod : Real.exp 2 * Real.exp (-(2 : ℝ)) = 1 := by
    rw [← Real.exp_add, show (2 : ℝ) + -(2 : ℝ) = 0 by norm_num, Real.exp_zero]
  have hne : (0 : ℝ) ≤ Real.exp (-(2 : ℝ)) := (Real.exp_pos _).le
  have t : (4 : ℝ) * Real.exp (-(2 : ℝ)) ≤ Real.exp 2 * Real.exp (-(2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith [exp_two_ge]) hne
  rw [hprod] at t
  linarith
private theorem exp_neg_sq_le_pow (k : ℕ) (hk : 2 ≤ k) :
    Real.exp (-(k : ℝ) ^ 2) ≤ ((1 / 4 : ℝ)) ^ k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (2 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hkR]
  have h1 : Real.exp (-(k : ℝ) ^ 2) ≤ Real.exp (-(2 : ℝ) * (k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(2 : ℝ) * (k : ℝ)) = Real.exp (-(2 : ℝ)) ^ k := by
    rw [mul_comm]
    exact exp_nat_mul (-(2 : ℝ)) k
  have h4 : Real.exp (-(2 : ℝ)) ^ k ≤ ((1 / 4 : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_le k
  exact h1.trans (h2.le.trans h4)
private theorem sum_bound (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2), Real.exp (-(k : ℝ) ^ 2)) ≤
      3 / 2 - 4 / 3 * ((1 / 4 : ℝ)) ^ (m + 2) := by
  induction m with
  | zero =>
    have hbase : (∑ k ∈ Finset.range 2, Real.exp (-(k : ℝ) ^ 2)) =
        1 + Real.exp (-(1 : ℝ)) := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [show (0 + 2 : ℕ) = 2 by norm_num, hbase]
    have ht : (3 : ℝ) / 2 - 4 / 3 * ((1 / 4 : ℝ)) ^ 2 = 17 / 12 := by norm_num
    rw [ht]
    linarith [exp_neg_one_le]
  | succ m ih =>
    rw [show (m + 1 + 2 : ℕ) = (m + 2) + 1 by omega, Finset.sum_range_succ]
    have hf := exp_neg_sq_le_pow (m + 2) (by omega)
    have htail : (3 : ℝ) / 2 - 4 / 3 * ((1 / 4 : ℝ)) ^ ((m + 2) + 1) =
        3 / 2 - (1 / 3) * ((1 / 4 : ℝ)) ^ (m + 2) := by
      rw [pow_succ]
      ring
    rw [htail]
    linarith [ih, hf]
theorem sum_exp_neg_sq_le (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.exp (-(k : ℝ) ^ 2)) ≤ 3 / 2 := by
  match n with
  | 0 =>
    simp only [Finset.range_zero, Finset.sum_empty]
    norm_num
  | 1 =>
    rw [Finset.sum_range_one]
    norm_num
  | m + 2 =>
    have h := sum_bound m
    have hpos : (0 : ℝ) < ((1 / 4 : ℝ)) ^ (m + 2) := pow_pos (by norm_num) _
    linarith [h, hpos]
end Work.Deep.Conc.BruhnJoos
end
section
namespace Work.Deep.Conc.BruhnJoos
private lemma bj_quad (u w : ℝ) :
    4 * (u + 34 * w) ^ 2 - (u + 50 * w) ^ 2 - 16 * w ^ 2
      = 3 * u ^ 2 + 172 * (u * w) + 2108 * w ^ 2 := by ring
private lemma bj_main_abstract {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    16 * w ^ 2 ≤ 4 * (u + 34 * w) ^ 2 - (u + 50 * w) ^ 2 := by
  have e := bj_quad u w
  have p : 0 ≤ 3 * u ^ 2 + 172 * (u * w) + 2108 * w ^ 2 := by
    nlinarith [sq_nonneg u, sq_nonneg w, mul_nonneg hu hw]
  linarith
theorem exp_tail_comparison {c : ℝ} (hc : 1 ≤ c) {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht : 50 * c * Real.sqrt (s : ℝ) < t) :
    8 * Real.exp (-(t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
      ≤ 4 * Real.exp (-t ^ 2 / (16 * c ^ 2 * (s : ℝ))) := by
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < (s : ℝ) := by
    have h : (0 : ℕ) < s := by omega
    exact_mod_cast h
  have hsq : (Real.sqrt (s : ℝ)) ^ 2 = (s : ℝ) := Real.sq_sqrt hs0.le
  have hw : 0 < c * Real.sqrt (s : ℝ) := mul_pos hc0 (Real.sqrt_pos.mpr hs0)
  have ht' : 50 * (c * Real.sqrt (s : ℝ)) < t := by simpa only [mul_assoc] using ht
  have hu0 : 0 ≤ t - 50 * (c * Real.sqrt (s : ℝ)) := sub_nonneg.mpr ht'.le
  have hw0 : 0 ≤ c * Real.sqrt (s : ℝ) := hw.le
  have main : 16 * c ^ 2 * (s : ℝ) ≤ 4 * (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 - t ^ 2 := by
    have hma := bj_main_abstract hu0 hw0
    have e1 : 16 * (c * Real.sqrt (s : ℝ)) ^ 2 = 16 * c ^ 2 * (s : ℝ) := by
      rw [mul_pow, hsq]; ring
    have e2 : (t - 50 * (c * Real.sqrt (s : ℝ))) + 34 * (c * Real.sqrt (s : ℝ))
        = t - 16 * c * Real.sqrt (s : ℝ) := by ring
    have e3 : (t - 50 * (c * Real.sqrt (s : ℝ))) + 50 * (c * Real.sqrt (s : ℝ)) = t := by ring
    rw [e1, e2, e3] at hma
    exact hma
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (ne_of_gt hc0)
  have pos : 0 < 16 * c ^ 2 * (s : ℝ) := mul_pos (mul_pos (by norm_num) hc2) hs0
  have ln2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have master : Real.log 2 * (16 * c ^ 2 * (s : ℝ))
      ≤ 4 * (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 - t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right ln2 pos.le
    linarith
  have key : Real.log 2 ≤ (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
      - t ^ 2 / (16 * c ^ 2 * (s : ℝ)) := by
    have e2 : (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
        = 4 * (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (16 * c ^ 2 * (s : ℝ)) := by
      have h4ne : (4 : ℝ) ≠ 0 := by norm_num
      have hD : 4 * (4 * c ^ 2 * (s : ℝ)) = 16 * c ^ 2 * (s : ℝ) := by ring
      calc (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
          = 4 * (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * (4 * c ^ 2 * (s : ℝ))) :=
            (mul_div_mul_left _ _ h4ne).symm
        _ = 4 * (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (16 * c ^ 2 * (s : ℝ)) := by rw [hD]
    rw [e2, div_sub_div_same, le_div_iff₀ pos]
    exact master
  have hsub : Real.log 2 - (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
      ≤ -t ^ 2 / (16 * c ^ 2 * (s : ℝ)) := by
    have hneg : -(t ^ 2) / (16 * c ^ 2 * (s : ℝ)) = -(t ^ 2 / (16 * c ^ 2 * (s : ℝ))) := by ring
    rw [hneg]
    linarith
  have h2 : Real.exp (Real.log 2 - (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
      ≤ Real.exp (-t ^ 2 / (16 * c ^ 2 * (s : ℝ))) := Real.exp_le_exp.mpr hsub
  have hexp2 : Real.exp (Real.log 2) = 2 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hEq2 : Real.exp (Real.log 2 - (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
      = 2 * Real.exp (-(t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by
    have s1 : Real.log 2 - (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
        = Real.log 2 + (-(t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by
      have hnegA : -(t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))
          = -((t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by ring
      rw [hnegA, sub_eq_add_neg]
    rw [s1, Real.exp_add, hexp2]
  linarith
end Work.Deep.Conc.BruhnJoos
end
section
open scoped BigOperators
open Finset
namespace Work.Deep.Conc.BruhnJoos
open Work.Deep.Conc
section Basic
variable {Ω : Type*} [Fintype Ω]
lemma prob_le_prob_sdiff_add (S T : Set Ω) : prob S ≤ prob (S \ T) + prob T := by
  have hsub : S ⊆ (S \ T) ∪ T := by
    intro x hx
    by_cases h : x ∈ T
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  exact le_trans (prob_mono hsub) (prob_union_le _ _)
lemma prob_sdiff_ge (S T : Set Ω) : prob S - prob T ≤ prob (S \ T) := by
  linarith [prob_le_prob_sdiff_add S T]
end Basic
section TwoSet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {π : ι → Type*} [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)]
theorem two_set_level (hne : ∀ i, Nonempty (π i)) (X : (∀ i, π i) → ℝ)
    (c : ℝ) (hc : 1 ≤ c) (s : ℕ) (hs : 1 ≤ s) (Ωstar : Set (∀ i, π i))
    (hcert : ∀ u : ℝ, 0 < u → ∀ ω, ω ∉ Ωstar → ∃ I : Finset ι, I.card ≤ s ∧
      ∀ ω', ω' ∉ Ωstar → ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) < u / c →
        X ω' < X ω + u) :
    ∀ a h : ℝ, 0 < h →
      prob ({ω | a + h ≤ X ω} ∩ Ωstarᶜ) * prob ({ω | X ω ≤ a} ∩ Ωstarᶜ)
        ≤ Real.exp (- h ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by
  intro a h hh
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hcert' : ∀ ω ∈ ({ω | X ω ≤ a} ∩ Ωstarᶜ),
      ∃ I : Finset ι, I.card ≤ s ∧
        ∀ ω' ∈ ({ω | a + h ≤ X ω} ∩ Ωstarᶜ),
          h / c ≤ ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0) := by
    intro ω hω
    have hωX : X ω ≤ a := by simpa using hω.1
    have hωΩ : ω ∉ Ωstar := hω.2
    have hu : 0 < a + h - X ω := by linarith
    obtain ⟨I, hIcard, hI⟩ := hcert (a + h - X ω) hu ω hωΩ
    refine ⟨I, hIcard, fun ω' hω' => ?_⟩
    have hω'X : a + h ≤ X ω' := by simpa using hω'.1
    have hω'Ω : ω' ∉ Ωstar := hω'.2
    have hle : (a + h - X ω) / c ≤ ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) := by
      by_contra hlt
      rw [not_le] at hlt
      have := hI ω' hω'Ω hlt
      linarith
    have hcard : ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ)
        = ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : ω i ≠ ω' i <;> simp [h]
    calc h / c ≤ (a + h - X ω) / c := div_le_div_of_nonneg_right (by linarith) hcpos.le
      _ ≤ ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) := hle
      _ = ∑ i ∈ I, (if ω i ≠ ω' i then (1 : ℝ) else 0) := hcard
  have key := talagrand_certified hne ({ω | a + h ≤ X ω} ∩ Ωstarᶜ) ({ω | X ω ≤ a} ∩ Ωstarᶜ)
      (h / c) (div_nonneg hh.le hcpos.le) s hs hcert'
  have hexp : - (h / c) ^ 2 / (4 * (s : ℝ)) = - h ^ 2 / (4 * c ^ 2 * (s : ℝ)) := by
    field_simp
  rwa [hexp] at key
theorem upper_tail (hne : ∀ i, Nonempty (π i)) (X : (∀ i, π i) → ℝ)
    (c : ℝ) (hc : 1 ≤ c) (s : ℕ) (hs : 1 ≤ s) (Ωstar : Set (∀ i, π i))
    (hcert : ∀ u : ℝ, 0 < u → ∀ ω, ω ∉ Ωstar → ∃ I : Finset ι, I.card ≤ s ∧
      ∀ ω', ω' ∉ Ωstar → ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) < u / c →
        X ω' < X ω + u)
    (m : ℝ) (hm : (1 / 2 : ℝ) ≤ prob {ω | X ω ≤ m})
    (hp : prob Ωstar ≤ 1 / 4) :
    ∀ u : ℝ, 0 ≤ u → prob {ω | m + u ≤ X ω}
      ≤ 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) + prob Ωstar := by
  intro u hu
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  rcases eq_or_lt_of_le hu with h0 | hpos
  · subst h0
    have h1 : prob {ω : ∀ i, π i | m + 0 ≤ X ω} ≤ 1 := prob_le_one _ Fintype.card_pos
    have h2 : 4 * Real.exp (- (0 : ℝ) ^ 2 / (4 * c ^ 2 * (s : ℝ))) + prob Ωstar
        = 4 + prob Ωstar := by simp
    rw [h2]
    linarith [prob_nonneg Ωstar]
  · have hB : (1 / 4 : ℝ) ≤ prob ({ω | X ω ≤ m} ∩ Ωstarᶜ) := by
      have h := prob_sdiff_ge (S := {ω | X ω ≤ m}) (T := Ωstar)
      rw [Set.diff_eq] at h
      linarith
    have hts := two_set_level hne X c hc s hs Ωstar hcert m u hpos
    have hA : prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ)
        ≤ 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by
      have hA0 : 0 ≤ prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ) := prob_nonneg _
      have h1 : prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ) * (1 / 4)
          ≤ Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_left hB hA0) hts
      have h4 : (0 : ℝ) < 1 / 4 := by norm_num
      calc prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ)
          = prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ) * (1 / 4) / (1 / 4) := by ring
        _ ≤ Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) / (1 / 4) :=
            div_le_div_of_nonneg_right h1 h4.le
        _ = 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by ring
    have hP : prob {ω | m + u ≤ X ω}
        ≤ prob ({ω | m + u ≤ X ω} ∩ Ωstarᶜ) + prob Ωstar := by
      have h := prob_le_prob_sdiff_add {ω | m + u ≤ X ω} Ωstar
      rwa [Set.diff_eq] at h
    linarith
theorem lower_tail (hne : ∀ i, Nonempty (π i)) (X : (∀ i, π i) → ℝ)
    (c : ℝ) (hc : 1 ≤ c) (s : ℕ) (hs : 1 ≤ s) (Ωstar : Set (∀ i, π i))
    (hcert : ∀ u : ℝ, 0 < u → ∀ ω, ω ∉ Ωstar → ∃ I : Finset ι, I.card ≤ s ∧
      ∀ ω', ω' ∉ Ωstar → ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) < u / c →
        X ω' < X ω + u)
    (m : ℝ) (hm : (1 / 2 : ℝ) ≤ prob {ω | m ≤ X ω})
    (hp : prob Ωstar ≤ 1 / 4) :
    ∀ u : ℝ, 0 ≤ u → prob {ω | X ω ≤ m - u}
      ≤ 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) + prob Ωstar := by
  intro u hu
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  rcases eq_or_lt_of_le hu with h0 | hpos
  · subst h0
    have h1 : prob {ω : ∀ i, π i | X ω ≤ m - 0} ≤ 1 := prob_le_one _ Fintype.card_pos
    have h2 : 4 * Real.exp (- (0 : ℝ) ^ 2 / (4 * c ^ 2 * (s : ℝ))) + prob Ωstar
        = 4 + prob Ωstar := by simp
    rw [h2]
    linarith [prob_nonneg Ωstar]
  · have hB : (1 / 4 : ℝ) ≤ prob ({ω | m ≤ X ω} ∩ Ωstarᶜ) := by
      have h := prob_sdiff_ge (S := {ω | m ≤ X ω}) (T := Ωstar)
      rw [Set.diff_eq] at h
      linarith
    have hts := two_set_level hne X c hc s hs Ωstar hcert (m - u) u hpos
    have hsub : ({ω | (m - u) + u ≤ X ω} : Set (∀ i, π i)) = {ω | m ≤ X ω} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      constructor <;> intro h <;> linarith
    rw [hsub] at hts
    have hA : prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ)
        ≤ 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by
      have hA0 : 0 ≤ prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ) := prob_nonneg _
      have hcomm : prob ({ω | m ≤ X ω} ∩ Ωstarᶜ) * prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ)
          = prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ) * prob ({ω | m ≤ X ω} ∩ Ωstarᶜ) := by ring
      rw [hcomm] at hts
      have h1 : prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ) * (1 / 4)
          ≤ Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_left hB hA0) hts
      have h4 : (0 : ℝ) < 1 / 4 := by norm_num
      calc prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ)
          = prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ) * (1 / 4) / (1 / 4) := by ring
        _ ≤ Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) / (1 / 4) :=
            div_le_div_of_nonneg_right h1 h4.le
        _ = 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) := by ring
    have hP : prob {ω | X ω ≤ m - u}
        ≤ prob ({ω | X ω ≤ m - u} ∩ Ωstarᶜ) + prob Ωstar := by
      have h := prob_le_prob_sdiff_add {ω | X ω ≤ m - u} Ωstar
      rwa [Set.diff_eq] at h
    linarith
theorem grid_expect_le (hne : ∀ i, Nonempty (π i)) (X : (∀ i, π i) → ℝ)
    (m : ℝ) (M c : ℝ) (s : ℕ) (hM : 1 ≤ M) (hmM : |m| ≤ M)
    (hXabs : ∀ ω, |X ω| ≤ M) (hc : 1 ≤ c) (hs : 1 ≤ s) (Ωstar : Set (∀ i, π i))
    (hexc : prob Ωstar ≤ 1 / M ^ 2)
    (hupper : ∀ u : ℝ, 0 ≤ u → prob {ω | m + u ≤ X ω}
      ≤ 4 * Real.exp (- u ^ 2 / (4 * c ^ 2 * (s : ℝ))) + prob Ωstar) :
    expect (fun ω => max (X ω - m) 0) ≤ 16 * c * Real.sqrt (s : ℝ) := by
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  set K : ℝ := 4 * c ^ 2 * (s : ℝ) with hK
  set δ : ℝ := 2 * c * Real.sqrt (s : ℝ) with hδ
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hKpos : 0 < K := by rw [hK]; positivity
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδsq : δ ^ 2 = K := by
    rw [hδ, hK, mul_pow, mul_pow, Real.sq_sqrt hsR.le]
    ring
  have hcs : 1 ≤ c * Real.sqrt (s : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (s : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
    nlinarith
  set n : ℕ := Nat.floor (2 * M / δ) + 1 with hn
  have hL : (0 : ℝ) < 2 * M := by linarith
  have hn' : 2 * M < (n : ℝ) * δ := by
    rw [hn, Nat.cast_add, Nat.cast_one]
    have h := Nat.lt_floor_add_one (2 * M / δ)
    have h2 := mul_lt_mul_of_pos_right h hδpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
  have hY0 : ∀ ω, 0 ≤ max (X ω - m) 0 := fun ω => le_max_right _ _
  have hYL : ∀ ω, max (X ω - m) 0 ≤ 2 * M := by
    intro ω
    have h1 : X ω ≤ M := (abs_le.mp (hXabs ω)).2
    have h2 : -M ≤ m := (abs_le.mp hmM).1
    have h3 : X ω - m ≤ 2 * M := by linarith
    exact max_le h3 (by linarith)
  have hgrid := expect_le_grid (fun ω => max (X ω - m) 0) hδpos hL hY0 hYL hn'
  have harg : ∀ k : ℕ, - (((k : ℝ) * δ) ^ 2) / K = - ((k : ℝ) ^ 2) := by
    intro k
    rw [mul_pow, hδsq]
    field_simp
  have hterm : ∀ k ∈ Finset.range n,
      prob {ω | (k : ℝ) * δ ≤ max (X ω - m) 0}
        ≤ 4 * Real.exp (- ((k : ℝ) ^ 2)) + prob Ωstar := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have h1 : prob {ω : ∀ i, π i | ((0 : ℕ) : ℝ) * δ ≤ max (X ω - m) 0} ≤ 1 :=
        prob_le_one _ Fintype.card_pos
      have h2 : Real.exp (- (((0 : ℕ) : ℝ) ^ 2)) = 1 := by norm_num
      rw [h2]
      linarith [prob_nonneg Ωstar]
    · have hkpos' : 0 < (k : ℝ) * δ := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        nlinarith
      have hset : {ω | (k : ℝ) * δ ≤ max (X ω - m) 0} = {ω | m + (k : ℝ) * δ ≤ X ω} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h
          have h0 : (0 : ℝ) ≤ X ω - m := by
            by_contra hc0
            rw [not_le] at hc0
            have : max (X ω - m) 0 = 0 := max_eq_right hc0.le
            linarith
          rw [max_eq_left h0] at h
          linarith
        · intro h
          have h0 : (0 : ℝ) ≤ X ω - m := by linarith
          rw [max_eq_left h0]
          linarith
      have h := hupper ((k : ℝ) * δ) hkpos'.le
      rw [harg k] at h
      rw [hset]
      exact h
  have hsum_bound : (∑ k ∈ Finset.range n, prob {ω | (k : ℝ) * δ ≤ max (X ω - m) 0})
      ≤ ∑ k ∈ Finset.range n, (4 * Real.exp (- ((k : ℝ) ^ 2)) + prob Ωstar) :=
    Finset.sum_le_sum hterm
  have hsumid : (∑ k ∈ Finset.range n,
        (4 * Real.exp (- ((k : ℝ) ^ 2)) + prob Ωstar))
      = 4 * (∑ k ∈ Finset.range n, Real.exp (- ((k : ℝ) ^ 2)))
        + (n : ℝ) * prob Ωstar := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hnp : δ * (n : ℝ) * prob Ωstar ≤ 4 * c * Real.sqrt (s : ℝ) := by
    have hnδ : (n : ℝ) * δ ≤ 2 * M + δ := by
      have hf : (((Nat.floor (2 * M / δ)) : ℕ) : ℝ) ≤ 2 * M / δ :=
        Nat.floor_le (by positivity)
      have hcast : (n : ℝ) = (((Nat.floor (2 * M / δ)) : ℕ) : ℝ) + 1 := by
        rw [hn, Nat.cast_add, Nat.cast_one]
      rw [hcast, add_mul, one_mul]
      have h2 : (((Nat.floor (2 * M / δ)) : ℕ) : ℝ) * δ ≤ (2 * M / δ) * δ :=
        mul_le_mul_of_nonneg_right hf hδpos.le
      rw [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h2
      linarith
    have h1 : δ * (n : ℝ) * prob Ωstar ≤ (2 * M + δ) * prob Ωstar := by
      have h3 : δ * (n : ℝ) = (n : ℝ) * δ := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right hnδ (prob_nonneg Ωstar)
    refine le_trans h1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left hexc (by linarith : (0 : ℝ) ≤ 2 * M + δ)) ?_
    have h3 : (2 * M + δ) * (1 / M ^ 2) ≤ 2 + δ := by
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < M ^ 2)]
      have hfac : (2 + δ) * M ^ 2 - (2 * M + δ) = (M - 1) * (2 * M + δ * (M + 1)) := by ring
      have hnn : 0 ≤ (M - 1) * (2 * M + δ * (M + 1)) :=
        mul_nonneg (by linarith) (by nlinarith [hδpos.le, hM])
      linarith
    have h4 : 2 + δ ≤ 4 * c * Real.sqrt (s : ℝ) := by
      rw [hδ]
      linarith
    linarith
  calc expect (fun ω => max (X ω - m) 0)
      ≤ δ * ∑ k ∈ Finset.range n, prob {ω | (k : ℝ) * δ ≤ max (X ω - m) 0} := hgrid
    _ ≤ δ * ∑ k ∈ Finset.range n, (4 * Real.exp (- ((k : ℝ) ^ 2)) + prob Ωstar) :=
        mul_le_mul_of_nonneg_left hsum_bound hδpos.le
    _ = 4 * δ * (∑ k ∈ Finset.range n, Real.exp (- ((k : ℝ) ^ 2)))
          + δ * (n : ℝ) * prob Ωstar := by
        rw [hsumid]; ring
    _ ≤ 4 * δ * (3 / 2) + δ * (n : ℝ) * prob Ωstar := by
        have hS := sum_exp_neg_sq_le n
        have h4δ : (0 : ℝ) ≤ 4 * δ := by positivity
        have := mul_le_mul_of_nonneg_left hS h4δ
        linarith
    _ ≤ 16 * c * Real.sqrt (s : ℝ) := by
        have h1 : 4 * δ * (3 / 2) = 12 * c * Real.sqrt (s : ℝ) := by rw [hδ]; ring
        linarith
theorem median_to_mean (hne : ∀ i, Nonempty (π i)) (X : (∀ i, π i) → ℝ)
    (M : ℝ) (hM : 1 ≤ M) (hsup : ∀ ω, |X ω| ≤ M)
    (c : ℝ) (hc : 1 ≤ c) (s : ℕ) (hs : 1 ≤ s) (Ωstar : Set (∀ i, π i))
    (hexc : prob Ωstar ≤ 1 / M ^ 2)
    (hcert : ∀ u : ℝ, 0 < u → ∀ ω, ω ∉ Ωstar → ∃ I : Finset ι, I.card ≤ s ∧
      ∀ ω', ω' ∉ Ωstar → ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) < u / c →
        X ω' < X ω + u)
    (hp : prob Ωstar ≤ 1 / 4)
    (m : ℝ) (hmrange : m ∈ Set.range X)
    (hmt : (1 / 2 : ℝ) ≤ prob {ω | X ω ≤ m})
    (hmb : (1 / 2 : ℝ) ≤ prob {ω | m ≤ X ω}) :
    |expect X - m| ≤ 16 * c * Real.sqrt (s : ℝ) := by
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  have hmM : |m| ≤ M := by
    obtain ⟨ω, hω⟩ := hmrange
    rw [← hω]
    exact hsup ω
  have hupper := upper_tail hne X c hc s hs Ωstar hcert m hmt hp
  have hlower := lower_tail hne X c hc s hs Ωstar hcert m hmb hp
  have hE1 := grid_expect_le hne X m M c s hM hmM hsup hc hs Ωstar hexc hupper
  have hE2 : expect (fun ω => max (m - X ω) 0) ≤ 16 * c * Real.sqrt (s : ℝ) := by
    have hneg : expect (fun ω => max ((-X) ω - (-m)) 0) ≤ 16 * c * Real.sqrt (s : ℝ) := by
      refine grid_expect_le hne (fun ω => -X ω) (-m) M c s hM ?_ ?_ hc hs Ωstar hexc ?_
      · simpa using hmM
      · intro ω; simpa using hsup ω
      · intro u hu
        have hset : {ω : ∀ i, π i | -m + u ≤ -X ω} = {ω | X ω ≤ m - u} := by
          ext ω
          simp only [Set.mem_setOf_eq]
          constructor <;> intro h <;> linarith
        rw [hset]
        exact hlower u hu
    have hfun : (fun ω => max (m - X ω) 0) = fun ω => max ((-X) ω - -m) 0 := by
      funext ω
      have hω' : m - X ω = (-X) ω - -m := by simp only [Pi.neg_apply]; ring
      rw [hω']
    rw [hfun]
    exact hneg
  have h1 : expect X - m ≤ 16 * c * Real.sqrt (s : ℝ) := by
    have hsub : expect (fun ω => X ω - m) = expect X - m := by
      have h : (fun ω => X ω - m) = X - (fun _ => m) := rfl
      rw [h, expect_sub, expect_const]
    have hmono : expect (fun ω => X ω - m) ≤ expect (fun ω => max (X ω - m) 0) :=
      expect_mono' (fun ω => le_max_left _ _)
    rw [hsub] at hmono
    linarith
  have h2 : m - expect X ≤ 16 * c * Real.sqrt (s : ℝ) := by
    have hsub : expect (fun ω => m - X ω) = m - expect X := by
      have h : (fun ω => m - X ω) = (fun _ => m) - X := rfl
      rw [h, expect_sub, expect_const]
    have hmono : expect (fun ω => m - X ω) ≤ expect (fun ω => max (m - X ω) 0) :=
      expect_mono' (fun ω => le_max_left _ _)
    rw [hsub] at hmono
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩
end TwoSet
theorem bruhn_joos_talagrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → Type*} [∀ i, Fintype (π i)] [∀ i, DecidableEq (π i)]
    (hne : ∀ i, Nonempty (π i))
    (X : (∀ i, π i) → ℝ) (M : ℝ) (hM : 1 ≤ M) (hsup : ∀ ω, |X ω| ≤ M)
    (c : ℝ) (hc : 1 ≤ c) (s : ℕ) (hs : 1 ≤ s)
    (Ωstar : Set (∀ i, π i)) (hexc : Work.Deep.Conc.prob Ωstar ≤ 1 / M ^ 2)
    (hcert : ∀ u : ℝ, 0 < u → ∀ ω, ω ∉ Ωstar →
      ∃ I : Finset ι, I.card ≤ s ∧
        ∀ ω', ω' ∉ Ωstar →
          ((I.filter (fun i => ω i ≠ ω' i)).card : ℝ) < u / c → X ω' < X ω + u) :
    ∀ t : ℝ, 50 * c * Real.sqrt (s : ℝ) < t →
      Work.Deep.Conc.prob {ω | t ≤ |X ω - Work.Deep.Conc.expect X|}
        ≤ 4 * Real.exp (- t ^ 2 / (16 * c ^ 2 * (s : ℝ))) + 4 * Work.Deep.Conc.prob Ωstar := by
  classical
  intro t ht
  haveI : Nonempty (∀ i, π i) := ⟨fun i => Classical.choice (hne i)⟩
  have hcs : 1 ≤ c * Real.sqrt (s : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (s : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
    nlinarith
  have hexp_pos : 0 < Real.exp (- t ^ 2 / (16 * c ^ 2 * (s : ℝ))) := Real.exp_pos _
  by_cases hp : Work.Deep.Conc.prob Ωstar ≤ 1 / 4
  · obtain ⟨m, hmrange, hmt, hmb⟩ := exists_median X
    have hΔ := median_to_mean hne X M hM hsup c hc s hs Ωstar hexc hcert hp m hmrange hmt hmb
    have hu : 0 < t - 16 * c * Real.sqrt (s : ℝ) := by nlinarith
    have hsub : {ω | t ≤ |X ω - Work.Deep.Conc.expect X|} ⊆
        {ω | m + (t - 16 * c * Real.sqrt (s : ℝ)) ≤ X ω} ∪
        {ω | X ω ≤ m - (t - 16 * c * Real.sqrt (s : ℝ))} := by
      intro ω hω
      have h1 : t ≤ |X ω - m| + 16 * c * Real.sqrt (s : ℝ) := by
        calc t ≤ |X ω - Work.Deep.Conc.expect X| := hω
          _ ≤ |X ω - m| + |m - Work.Deep.Conc.expect X| := abs_sub_le _ _ _
          _ ≤ |X ω - m| + 16 * c * Real.sqrt (s : ℝ) := by
              rw [abs_sub_comm] at hΔ
              linarith
      have h2 : t - 16 * c * Real.sqrt (s : ℝ) ≤ |X ω - m| := by linarith
      rcases abs_cases (X ω - m) with ⟨h, -⟩ | ⟨h, -⟩
      · left
        simp only [Set.mem_ofPred_eq]
        linarith
      · right
        simp only [Set.mem_ofPred_eq]
        linarith
    have hU := upper_tail hne X c hc s hs Ωstar hcert m hmt hp
      (t - 16 * c * Real.sqrt (s : ℝ)) hu.le
    have hL := lower_tail hne X c hc s hs Ωstar hcert m hmb hp
      (t - 16 * c * Real.sqrt (s : ℝ)) hu.le
    have hcmp := exp_tail_comparison hc hs ht
    calc Work.Deep.Conc.prob {ω | t ≤ |X ω - Work.Deep.Conc.expect X|}
        ≤ Work.Deep.Conc.prob
            ({ω | m + (t - 16 * c * Real.sqrt (s : ℝ)) ≤ X ω} ∪
             {ω | X ω ≤ m - (t - 16 * c * Real.sqrt (s : ℝ))}) := prob_mono hsub
      _ ≤ Work.Deep.Conc.prob {ω | m + (t - 16 * c * Real.sqrt (s : ℝ)) ≤ X ω}
            + Work.Deep.Conc.prob {ω | X ω ≤ m - (t - 16 * c * Real.sqrt (s : ℝ))} :=
          prob_union_le _ _
      _ ≤ (4 * Real.exp (- (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
              + Work.Deep.Conc.prob Ωstar)
            + (4 * Real.exp (- (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
              + Work.Deep.Conc.prob Ωstar) := add_le_add hU hL
      _ = 8 * Real.exp (- (t - 16 * c * Real.sqrt (s : ℝ)) ^ 2 / (4 * c ^ 2 * (s : ℝ)))
            + 2 * Work.Deep.Conc.prob Ωstar := by ring
      _ ≤ 4 * Real.exp (- t ^ 2 / (16 * c ^ 2 * (s : ℝ))) + 4 * Work.Deep.Conc.prob Ωstar := by
          have hpnn : (0 : ℝ) ≤ Work.Deep.Conc.prob Ωstar := prob_nonneg Ωstar
          linarith [hcmp]
  · rw [not_le] at hp
    have h1 : Work.Deep.Conc.prob {ω | t ≤ |X ω - Work.Deep.Conc.expect X|} ≤ 1 :=
      prob_le_one _ Fintype.card_pos
    have h2 : (1 : ℝ) ≤ 4 * Real.exp (- t ^ 2 / (16 * c ^ 2 * (s : ℝ)))
        + 4 * Work.Deep.Conc.prob Ωstar := by
      have h3 : (1 : ℝ) ≤ 4 * Work.Deep.Conc.prob Ωstar := by linarith
      linarith
    linarith
end Work.Deep.Conc.BruhnJoos
end
section
namespace MolloyReed.SafeConcentration
open Work.Deep.Conc MolloyReed.SafePairRound
theorem probability_as_count {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    prob {ω | P ω} = ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω := by
  classical
  rw [prob_eq_sum]
  congr 1
  simp [Set.indicator_apply]
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
theorem score_tail (hk : 0 < k) (score : (V → Fin k) → ℕ)
    (bounded : ∀ f, score f ≤ k)
    (cert : ∀ f, ∃ J : Finset V, J.card ≤ 3*k ∧
      ∀ g, score f ≤ score g + 2 * (J.filter (fun v => f v ≠ g v)).card)
    (t : ℝ) (ht : 100 * Real.sqrt (3*(k:ℝ)) < t) :
    prob {f | t ≤ |(score f : ℝ) - expect (fun g => (score g : ℝ))|} ≤
      4 * Real.exp (-(t^2)/(192*(k:ℝ))) := by
  classical
  let F (f : V → Fin k) : ℝ := score f
  let X (f : V → Fin k) := -F f
  have hM : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have sup (f : V → Fin k) : |X f| ≤ k := by
    change |-(score f : ℝ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast bounded f
  have certificates : ∀ u : ℝ, 0 < u → ∀ f : V → Fin k, f ∉ (∅ : Set (V → Fin k)) →
      ∃ I : Finset V, I.card ≤ 3*k ∧ ∀ g : V → Fin k, g ∉ (∅ : Set (V → Fin k)) →
        ((I.filter (fun i => f i ≠ g i)).card : ℝ) < u/2 → X g < X f + u := by
    intro u hu f _
    obtain ⟨I, hi, hlose⟩ := cert f
    refine ⟨I, hi, ?_⟩
    intro g _ hdist
    have h : (score f : ℝ) ≤ score g + 2*((I.filter (fun i => f i ≠ g i)).card : ℝ) := by
      exact_mod_cast hlose g
    change -(score g : ℝ) < -(score f : ℝ) + u
    linarith
  have hcut : (50 : ℝ) * 2 * Real.sqrt ((3*k : ℕ) : ℝ) < t := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, show (50:ℝ)*2 = 100 by norm_num] using ht
  have tail := BruhnJoos.bruhn_joos_talagrand (π := fun _ : V => Fin k)
    (fun _ => ⟨⟨0,hk⟩⟩) X (k:ℝ) hM sup 2 (by norm_num) (3*k) (by omega)
    ∅ (by rw [prob_empty]; positivity) certificates t hcut
  have negexp : expect X = -expect F := by
    simp [X, expect, Finset.sum_neg_distrib, neg_div]
  have event : {f | t ≤ |X f - expect X|} =
      {f | t ≤ |(score f : ℝ) - expect (fun g => (score g : ℝ))|} := by
    ext f
    change t ≤ |X f - expect X| ↔ t ≤ |F f - expect F|
    rw [negexp]
    change t ≤ |-F f - -expect F| ↔ _
    rw [neg_sub_neg, abs_sub_comm]
  rw [event, prob_empty, mul_zero, add_zero] at tail
  convert tail using 3
  push_cast
  ring
end MolloyReed.SafeConcentration
end
section
namespace MolloyReed.BlankPairWitness
open Finset SafePairRound SafeWitness
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
variable (P : V → Fin k → Prop) (v : V)
def allowed (a : Fin k) (x y : V) : Prop :=
  G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧ P x a ∧ P y a
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem flip {a x y} (h : allowed G P v a x y) : allowed G P v a y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun t => h.2.2.2.1 t.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
noncomputable def heard (f : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x y, allowed G P v a x y ∧ f x = a ∧ f y = a)
noncomputable def tainted (f : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x y, allowed G P v a x y ∧ f x = a ∧ f y = a ∧ ¬ Safe G label f x)
noncomputable def keptColors (old : V → Option (Fin k)) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x y, allowed G P v a x y ∧ old x = some a ∧ old y = some a)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem tainted_sub (f : V → Fin k) : tainted G label P v f ⊆ heard G P v f := by
  intro a ha
  obtain ⟨x,y,h,fx,fy,_⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,x,y,h,fx,fy⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem kept_lower (f : V → Fin k) :
    (heard G P v f).card - (tainted G label P v f).card ≤ (keptColors G P v (clean G label f)).card := by
  rw [←card_sdiff_of_subset (tainted_sub G label P v f)]
  apply card_le_card
  intro a ha
  obtain ⟨x,y,h,fx,fy⟩ := (mem_filter.mp (mem_sdiff.mp ha).1).2
  refine mem_filter.mpr ⟨mem_univ _,x,y,h,(clean_eq_some G label).mpr ⟨?_,fx⟩,
    (clean_eq_some G label).mpr ⟨?_,fy⟩⟩
  · by_contra no
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,x,y,h,fx,fy,no⟩)
  · by_contra no
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,y,x,flip G P v h,fy,fx,no⟩)
omit [DecidableRel G.Adj] in
theorem heard_certificate (f : V → Fin k) :
    ∃ J : Finset V, J.card ≤ (heard G P v f).card*2 ∧
      ∀ g, (heard G P v f).card ≤ (heard G P v g).card + (J.filter (fun i => f i ≠ g i)).card := by
  classical
  let A := heard G P v f
  have sources (a : A) : ∃ x y, allowed G P v a.val x y ∧ f x = a.val ∧ f y = a.val :=
    (mem_filter.mp a.property).2
  choose x y hp fx fy using sources
  let cert (a : A) : Finset V := {x a,y a}
  have color (a : A) (w : V) (hw : w ∈ cert a) : f w = a.val := by
    rcases mem_insert.mp hw with hx | hy
    · exact hx ▸ fx a
    · exact (mem_singleton.mp hy) ▸ fy a
  have overlap (w : V) : (univ.filter (fun a => w ∈ cert a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact Subtype.ext ((color a w (mem_filter.mp ha).2).symm.trans (color b w (mem_filter.mp hb).2))
  have stable (a : A) (g) (keep : ∀ i ∈ cert a, f i = g i) : a.val ∈ heard G P v g :=
    mem_filter.mpr ⟨mem_univ _,x a,y a,hp a,(keep _ (by simp [cert])).symm.trans (fx a),
      (keep _ (by simp [cert])).symm.trans (fy a)⟩
  simpa only [one_mul] using pack_witness (heard G P v) f cert 2 1 (fun _ => card_le_two) overlap stable
theorem tainted_certificate
    (proper : ∀ x t t', G.Adj x t → G.Adj x t' → label x t = label x t' → t = t')
    (f : V → Fin k) :
    ∃ J : Finset V, J.card ≤ (tainted G label P v f).card * 3 ∧
      ∀ g, (tainted G label P v f).card ≤ (tainted G label P v g).card +
        2 * (J.filter (fun t => f t ≠ g t)).card := by
  classical
  let A := tainted G label P v f
  have sources (a : A) : ∃ x y, allowed G P v a.val x y ∧ f x = a.val ∧ f y = a.val ∧ ¬Safe G label f x :=
    (mem_filter.mp a.property).2
  choose x y hp fx fy unsafeX using sources
  let S (t : V) := univ.filter (fun w => G.Adj w t ∧ label w t = f w)
  have recv {w t t'} (h : w ∈ S t) (h' : w ∈ S t') : t = t' := by
    obtain ⟨a, e⟩ := (mem_filter.mp h).2
    obtain ⟨a', e'⟩ := (mem_filter.mp h').2
    exact proper w t t' a a' (e.trans e'.symm)
  obtain ⟨buddy, bmem, bne, binj⟩ := receiver_buddies S recv
  have blocker (a : A) : ∃ z, (G.Adj (x a) z ∧ f z = f (x a)) ∨
      (∃ t, x a ∈ S t ∧ z = buddy t (x a) ∧ z ∈ S t ∧ z ≠ x a) := by
    by_cases good : ∀ w, G.Adj (x a) w → f w ≠ f (x a)
    · have failed : ¬(∀ t, G.Adj (x a) t → label (x a) t = f (x a) →
          ∀ w, G.Adj w t → label w t = f w → w = x a) := fun h => unsafeX a ⟨good,h⟩
      push Not at failed
      obtain ⟨t, hxt, hxe, w, hwt, hwe, ne⟩ := failed
      have hx : x a ∈ S t := mem_filter.mpr ⟨mem_univ _, hxt, hxe⟩
      have hw : w ∈ S t := mem_filter.mpr ⟨mem_univ _, hwt, hwe⟩
      have two : 2 ≤ (S t).card := by
        have h : ({w,x a} : Finset V) ⊆ S t := insert_subset hw (singleton_subset_iff.mpr hx)
        simpa [ne] using Finset.card_le_card h
      exact ⟨buddy t (x a), Or.inr ⟨t, hx, rfl, bmem _ _ hx, bne _ _ two hx⟩⟩
    · push Not at good
      obtain ⟨w, hw, eq⟩ := good
      exact ⟨w, Or.inl ⟨hw, eq⟩⟩
  choose z hz using blocker
  let cert (a : A) : Finset V := {x a, y a, z a}
  have other {a : A} {w : V} (in_cert : w ∈ cert a) (off : f w ≠ a.val) :
      ∃ t, x a ∈ S t ∧ w = buddy t (x a) := by
    simp only [cert, mem_insert, mem_singleton] at in_cert
    rcases in_cert with eq | eq | eq
    · exact (off (eq ▸ fx a)).elim
    · exact (off (eq ▸ fy a)).elim
    · rcases hz a with h | ⟨t, ht, eq', _, _⟩
      · exact (off ((congrArg f eq).trans (h.2.trans (fx a)))).elim
      · exact ⟨t, ht, eq.trans eq'⟩
  have overlap (w : V) : (univ.filter (fun a => w ∈ cert a)).card ≤ 2 := by
    let standard := univ.filter (fun a : A => f w = a.val)
    let auxiliary := univ.filter (fun a : A => w ∈ cert a ∧ f w ≠ a.val)
    have a1 : standard.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact Subtype.ext ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    have a2 : auxiliary.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨t, ht, h⟩ := other (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
      obtain ⟨t', ht', h'⟩ := other (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2
      have same := binj t (x a) t' (x b) ht ht' (h.symm.trans h')
      exact Subtype.ext ((fx a).symm.trans ((congrArg f same).trans (fx b)))
    have sub : univ.filter (fun a => w ∈ cert a) ⊆ standard ∪ auxiliary := by
      intro a ha
      by_cases h : f w = a.val
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2, h⟩)
    have total := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  have stable (a : A) (g) (hg : ∀ w ∈ cert a, f w = g w) : a.val ∈ tainted G label P v g := by
    have hx := hg (x a) (by simp [cert])
    have hy := hg (y a) (by simp [cert])
    have hzb := hg (z a) (by simp [cert])
    refine mem_filter.mpr ⟨mem_univ _,x a,y a,hp a,hx.symm.trans (fx a),hy.symm.trans (fy a),?_⟩
    intro safe
    rcases hz a with h | ⟨t, hxt, _, hzt, ne⟩
    · exact safe.1 (z a) h.1 (hzb.symm.trans (h.2.trans hx))
    · obtain ⟨ax', e⟩ := (mem_filter.mp hxt).2
      obtain ⟨az', e'⟩ := (mem_filter.mp hzt).2
      exact ne (safe.2 t ax' (e.trans hx) (z a) az' (e'.trans hzb))
  exact pack_witness (tainted G label P v) f cert 3 2 (fun _ => card_le_three) overlap stable
noncomputable def pairs (a : Fin k) :=
  (nonedges G v).filter (fun p => ∀ x ∈ p, P x a)
noncomputable def mass := ∑ a : Fin k, (pairs G P v a).card
theorem mass_eq_common_lists :
    mass G P v = ∑ p ∈ nonedges G v,(univ.filter (fun a : Fin k => ∀ x ∈ p, P x a)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := nonedges G v)
    (fun a p => ∀ x ∈ p, P x a)
private noncomputable def witness (p : Finset V) (a : Fin k) :=
  univ.filter (fun f : V → Fin k => (∀ z ∈ p, clean G label f z = some a) ∧
    ∀ z, G.Adj v z → f z = a → z ∈ p)
private theorem witness_pair {a : Fin k} {p : Finset V} (h : p ∈ pairs G P v a) :
    ∃ x y, p = {x,y} ∧ allowed G P v a x y := by
  obtain ⟨he,hP⟩ := mem_filter.mp h
  obtain ⟨hs,hi⟩ := mem_filter.mp he
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp card
  have hx : x ∈ ({x,y} : Finset V) := by simp
  have hy : y ∈ ({x,y} : Finset V) := by simp
  exact ⟨x,y,rfl,(G.mem_neighborFinset ..).mp (sub hx),(G.mem_neighborFinset ..).mp (sub hy),
    hne,hi x hx y hy,hP x hx,hP y hy⟩
private theorem witness_large (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    {a : Fin k} {p : Finset V} (hp : p ∈ pairs G P v a) :
    Fintype.card (V → Fin k) ≤ 2^60*k^2*(witness G label v p a).card := by
  obtain ⟨x,y,rfl,h⟩ := witness_pair G P v hp
  have b := safe_pair_probability G label hk deg symm proper v x y a h.2.2.1 h.2.2.2.1
  simp only [Fintype.card_fun,Fintype.card_fin]
  apply b.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro f hf
  obtain ⟨cx,cy,only⟩ := (mem_filter.mp hf).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact cx
    · exact (mem_singleton.mp hz) ▸ cy
  · intro z adj eq
    simpa using only z adj eq
private theorem witness_disjoint (a : Fin k) :
    (pairs G P v a : Set (Finset V)).PairwiseDisjoint (fun p => witness G label v p a) := by
  intro p hp q hq ne
  apply disjoint_left.mpr
  intro f fp fq
  obtain ⟨kp,cp⟩ := (mem_filter.mp fp).2
  obtain ⟨kq,cq⟩ := (mem_filter.mp fq).2
  have sp := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have sq := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  apply ne
  exact Subset.antisymm
    (fun z hz => cq z ((G.mem_neighborFinset ..).mp (sp hz)) ((clean_eq_some G label).mp (kp z hz)).2)
    (fun z hz => cp z ((G.mem_neighborFinset ..).mp (sq hz)) ((clean_eq_some G label).mp (kq z hz)).2)
private theorem witness_good {a : Fin k} {p : Finset V} (hp : p ∈ pairs G P v a)
    {f : V → Fin k} (wf : f ∈ witness G label v p a) : a ∈ heard G P v f \ tainted G label P v f := by
  obtain ⟨x,y,rfl,h⟩ := witness_pair G P v hp
  obtain ⟨both,only⟩ := (mem_filter.mp wf).2
  have cx := (clean_eq_some G label).mp (both x (by simp))
  have cy := (clean_eq_some G label).mp (both y (by simp))
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,y,h,cx.2,cy.2⟩,?_⟩
  intro bad
  obtain ⟨u,w,ok,fu,_,unsafeU⟩ := (mem_filter.mp bad).2
  exact unsafeU ((clean_eq_some G label).mp (both u (only u ok.1 fu))).1
theorem first_moment (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y) :
    mass G P v * Fintype.card (V → Fin k) ≤ 2^60*k^2 *
      ∑ f : V → Fin k, ((heard G P v f).card - (tainted G label P v f).card) := by
  let R (a : Fin k) (f : V → Fin k) := a ∈ heard G P v f \ tainted G label P v f
  have row (a : Fin k) : (pairs G P v a).card * Fintype.card (V → Fin k) ≤
      2^60*k^2*(univ.bipartiteAbove R a).card := by
    calc
      _ = ∑ _p ∈ pairs G P v a, Fintype.card (V → Fin k) := by simp
      _ ≤ ∑ p ∈ pairs G P v a, 2^60*k^2*(witness G label v p a).card :=
        sum_le_sum (fun p hp => witness_large G label P v hk deg symm proper hp)
      _ = 2^60*k^2*((pairs G P v a).biUnion (fun p => witness G label v p a)).card := by
        rw [card_biUnion (witness_disjoint G label P v a),mul_sum]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left _ (card_le_card ?_)
        intro f hf
        obtain ⟨p,hp,wf⟩ := mem_biUnion.mp hf
        exact (mem_bipartiteAbove R).mpr ⟨mem_univ _,witness_good G label P v hp wf⟩
  have col (f : V → Fin k) :
      (univ.bipartiteBelow R f).card = (heard G P v f).card-(tainted G label P v f).card := by
    have eq : univ.bipartiteBelow R f = heard G P v f \ tainted G label P v f := by ext a; simp [R]
    rw [eq,card_sdiff_of_subset (tainted_sub G label P v f)]
  calc
    _ = ∑ a : Fin k, (pairs G P v a).card * Fintype.card (V → Fin k) := by rw [←sum_mul]; rfl
    _ ≤ ∑ a : Fin k, 2^60*k^2*(univ.bipartiteAbove R a).card := sum_le_sum (fun a _ => row a)
    _ = _ := by rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]; simp_rw [col]
end MolloyReed.BlankPairWitness
end
section
namespace MolloyReed.PersistentReserve
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
def used (N : Finset V) (c : V → Option C) : Finset C :=
  (N.image c).eraseNone
def holes (N : Finset V) (c : V → Option C) : Finset V := N.filter (fun x => c x = none)
def Extends (c p : V → Option C) : Prop := ∀ v a, c v = some a → p v = some a
omit [DecidableEq V] [Fintype C] in
lemma mem_used {N : Finset V} {c : V → Option C} {a : C} :
    a ∈ used N c ↔ ∃ v ∈ N, c v = some a := by
  simp [used]
omit [DecidableEq V] in
theorem fresh_lower_bound (N : Finset V) (c p : V → Option C) (extendsOld : Extends c p) :
    Fintype.card C - ((used N c).card + (holes N c).card) ≤
      (univ \ used N p).card := by
  classical
  have sub : used N p ⊆ used N c ∪ used (holes N c) p := by
    intro a ha
    obtain ⟨x, hx, hp⟩ := mem_used.mp ha
    cases hc : c x with
    | none => exact mem_union_right _ (mem_used.mpr ⟨x, mem_filter.mpr ⟨hx, hc⟩, hp⟩)
    | some b =>
      have e : b = a := Option.some.inj ((extendsOld x b hc).symm.trans hp)
      exact mem_union_left _ (mem_used.mpr ⟨x, hx, e ▸ hc⟩)
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  have hholes : (used (holes N c) p).card ≤ (holes N c).card :=
    (Finset.card_eraseNone_le _).trans Finset.card_image_le
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  omega
def duplicateSurplus (N : Finset V) (c : V → Option C) : ℕ :=
  (N \ holes N c).card - (used N c).card
def repeated (N : Finset V) (c : V → Option C) : Finset C :=
  (used N c).filter (fun a => 2 ≤ (N.filter (fun v => c v = some a)).card)
omit [Fintype C] in
theorem repeated_le_surplus (N : Finset V) (c : V → Option C) :
    (repeated N c).card ≤ duplicateSurplus N c := by
  classical
  let S := N \ holes N c
  let colors := used N c
  let R (a : C) (v : V) := c v = some a
  have fiber (a : C) : S.bipartiteAbove R a = N.filter (fun v => c v = some a) := by
    ext v
    cases hv : c v <;> simp [Finset.bipartiteAbove, S, R, holes, hv]
  have hits (a : C) (ha : a ∈ colors) : 1 ≤ (S.bipartiteAbove R a).card := by
    obtain ⟨v, hN, hv⟩ := mem_used.mp ha
    rw [fiber]
    exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hN, hv⟩⟩
  have two (a : C) (ha : a ∈ repeated N c) : 2 ≤ (S.bipartiteAbove R a).card := by
    rw [fiber]
    exact (mem_filter.mp ha).2
  have hcount : colors.card + (repeated N c).card ≤ ∑ a ∈ colors, (S.bipartiteAbove R a).card := by
    have hsub : colors ∩ repeated N c = repeated N c := by
      ext a
      simp [repeated, colors]
    calc
      _ = ∑ a ∈ colors, (1 + if a ∈ repeated N c then 1 else 0 : ℕ) := by
        simp [Finset.sum_add_distrib, hsub]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by
        by_cases h : a ∈ repeated N c
        · simpa [h] using two a h
        · simpa [h] using hits a ha
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hcount
  have hbound : (∑ v ∈ S, (colors.bipartiteBelow R v).card) ≤ S.card := by
    calc
      _ ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ => by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        exact Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      _ = _ := by simp
  have h := hcount.trans hbound
  change (repeated N c).card ≤ S.card - colors.card
  omega
end MolloyReed.PersistentReserve
end
section
namespace MolloyReed.SparseTail
open Finset Filter Work.Deep.Conc SafePairRound
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
theorem eventually_tail_regime {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, 100 * Real.sqrt (3*(k:ℝ)) < b*k ∧
      8 * Real.exp (-(b^2 / 192) * k) * (k:ℝ)^8 ≤ 1 := by
  have hr : 0 < b^2 / 192 := by positivity
  have lim := (Real.summable_pow_mul_exp_neg_nat_mul 8 hr).tendsto_atTop_zero
  have ev := lim.eventually_lt_const (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt (30000/b^2)
  filter_upwards [ev, eventually_ge_atTop K] with n hn hkn
  have hnk : 30000/b^2 < (n:ℝ) := hK.trans_le (by exact_mod_cast hkn)
  have hs : 30000 < (n:ℝ)*b^2 := (div_lt_iff₀ (by positivity)).mp hnk
  have hnpos : 0 < (n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos hb)).trans hnk
  constructor
  · have hs' := mul_lt_mul_of_pos_right hs hnpos
    have hsqrt := Real.sq_sqrt (show 0 ≤ 3*(n:ℝ) by positivity)
    have nonneg := Real.sqrt_nonneg (3*(n:ℝ))
    have hbk : 0 < b*(n:ℝ) := mul_pos hb hnpos
    nlinarith [sq_nonneg (100*Real.sqrt (3*(n:ℝ)) - b*n)]
  · change (n:ℝ)^8 * Real.exp (-(b^2/192)*n) < 1/8 at hn
    linarith
end MolloyReed.SparseTail
end
section
namespace MolloyReed.LocalAvoidance
open Finset
def DependsOn {I A : Type*} (coords : Finset I) (P : (I → A) → Prop) : Prop :=
  ∀ f g, (∀ i ∈ coords, f i = g i) → (P f ↔ P g)
theorem exists_avoiding_local {I A J : Type*} [Fintype I] [Fintype A] [Nonempty A] [Fintype J]
    [DecidableEq I] [DecidableEq A] [DecidableEq J]
    (events : J → Finset (I → A)) (coords : J → Finset I) (near : J → Finset J)
    (dependsOn : ∀ j, DependsOn (coords j) (fun f => f ∈ events j))
    (separate : ∀ i j, j ≠ i → j ∉ near i → Disjoint (coords i) (coords j))
    (bound degree : ℕ) (size : ∀ j, (events j).card ≤ bound)
    (degreeBound : ∀ j, (near j).card ≤ degree)
    (rare : 2 * bound < Fintype.card (I → A))
    (load : 4 * (degree * bound) ≤ Fintype.card (I → A)) :
    ∃ f : I → A, ∀ j, f ∉ events j := by
  classical
  have remaining_iff (s : Finset J) (f : I → A) :
      f ∈ MolloyReed.Avoidance.remaining events s ↔ ∀ j ∈ s, f ∉ events j := by
    simp [MolloyReed.Avoidance.remaining]
  have neg (i : J) (s : Finset J) (hi : i ∉ s) (hd : Disjoint s (near i)) :
      (MolloyReed.Avoidance.remaining events s ∩ events i).card * Fintype.card (I → A) ≤
        (events i).card * (MolloyReed.Avoidance.remaining events s).card := by
    let R := MolloyReed.Avoidance.remaining events s
    let splice (a b : I → A) (v : I) := if v ∈ coords i then a v else b v
    let reassemble (p : ↥(R ∩ events i) × (I → A)) : ↥(events i) × ↥R := by
      refine (⟨splice p.1.val p.2, (dependsOn i p.1.val _ ?_).mp (mem_inter.mp p.1.property).2⟩,
        ⟨splice p.2 p.1.val, (remaining_iff s _).mpr ?_⟩)
      · intro v hv; simp [splice, hv]
      · intro j hj hbad
        apply (remaining_iff s p.1.val).mp (mem_inter.mp p.1.property).1 j hj
        apply (dependsOn j _ _ ?_).mp hbad
        intro v hv
        have hsep := separate i j (fun eq => hi (eq ▸ hj)) (Finset.disjoint_left.mp hd hj)
        have hn := Finset.disjoint_right.mp hsep hv
        simp [splice, hn]
    have inj : Function.Injective reassemble := by
      intro p q eq
      have h₁ := congrArg (fun z : ↥(events i) × ↥R => z.1.val) eq
      have h₂ := congrArg (fun z : ↥(events i) × ↥R => z.2.val) eq
      change splice p.1.val p.2 = splice q.1.val q.2 at h₁
      change splice p.2 p.1.val = splice q.2 q.1.val at h₂
      apply Prod.ext
      · apply Subtype.ext; funext v
        by_cases hv : v ∈ coords i
        · simpa [splice,hv] using congrFun h₁ v
        · simpa [splice,hv] using congrFun h₂ v
      · funext v
        by_cases hv : v ∈ coords i
        · simpa [splice,hv] using congrFun h₂ v
        · simpa [splice,hv] using congrFun h₁ v
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective reassemble inj
  have weight (i : J) : 4 * (∑ j ∈ near i, (events j).card) ≤ Fintype.card (I → A) := by
    refine le_trans (Nat.mul_le_mul_left 4 ?_) load
    calc
      ∑ j ∈ near i, (events j).card ≤ ∑ _j ∈ near i, bound := Finset.sum_le_sum (fun j _ => size j)
      _ = (near i).card * bound := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (degreeBound i)
  obtain ⟨f,h⟩ := MolloyReed.Avoidance.exists_avoiding events near Fintype.card_pos
    (fun i => (Nat.mul_le_mul_left _ (size i)).trans_lt rare) weight neg univ
  exact ⟨f, fun j => (remaining_iff _ _).mp h j (mem_univ _)⟩
end MolloyReed.LocalAvoidance
end
section
namespace MolloyReed.LocalAvoidance
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def step (v : V) := insert v (G.neighborFinset v)
def ball : ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => (step G v).biUnion (ball n)
private theorem mem_step {u v : V} : u ∈ step G v ↔ u = v ∨ G.Adj v u := by
  simp [step]
private theorem at_self (n : ℕ) (u : V) : u ∈ ball G n u := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact mem_biUnion.mpr ⟨u, (mem_step G).mpr (Or.inl rfl), ih⟩
private theorem one (v : V) : ball G 1 v = step G v := by ext x; simp [ball]
private theorem reach_add (a b : ℕ) (v w : V) : w ∈ ball G (a+b) v ↔
    ∃ z ∈ ball G a v, w ∈ ball G b z := by
  induction a generalizing v with
  | zero => simp [ball]
  | succ a ih =>
    rw [Nat.succ_add]
    constructor
    · intro h
      obtain ⟨u,hu,hw⟩ := mem_biUnion.mp h
      obtain ⟨z,hz,hzw⟩ := (ih u).mp hw
      exact ⟨z,mem_biUnion.mpr ⟨u,hu,hz⟩,hzw⟩
    · rintro ⟨z,hz,hzw⟩
      obtain ⟨u,hu,huz⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨u,hu,(ih u).mpr ⟨z,huz,hzw⟩⟩
private theorem reverse_reach (n : ℕ) {v w : V} (h : w ∈ ball G n v) : v ∈ ball G n w := by
  induction n generalizing v w with
  | zero => simpa [ball, eq_comm] using h
  | succ n ih =>
    obtain ⟨z,hvz,hzw⟩ := mem_biUnion.mp h
    apply (reach_add G n 1 w v).mpr
    refine ⟨z, ih hzw, ?_⟩
    rw [one,mem_step]
    exact ((mem_step G).mp hvz).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
theorem ball_size (d : ℕ) (deg : ∀ v, G.degree v ≤ d) (n : ℕ) (v : V) :
    (ball G n v).card ≤ (d+1)^n := by
  induction n generalizing v with
  | zero => simp [ball]
  | succ n ih =>
    have hs : (step G v).card ≤ d+1 := by
      refine (card_insert_le _ _).trans ?_
      rw [G.card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (deg v)
    calc
      (ball G (n+1) v).card ≤ ∑ u ∈ step G v, (ball G n u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ step G v, (d+1)^n := Finset.sum_le_sum (fun u _ => ih u)
      _ = (step G v).card * (d+1)^n := by simp
      _ ≤ (d+1) * (d+1)^n := Nat.mul_le_mul_right _ hs
      _ = _ := by rw [pow_succ, Nat.mul_comm]
theorem separated_supports {i j : V} (apart : j ∉ ball G 6 i) :
    Disjoint (ball G 3 i) (ball G 3 j) := by
  apply disjoint_left.mpr
  intro z hiz hjz
  exact apart ((reach_add G 3 3 i j).mpr ⟨z,hiz,reverse_reach G 3 hjz⟩)
theorem clean_depends_on_two {k : ℕ} (label : V → V → Fin k) (v : V) (f g : V → Fin k)
    (h : ∀ z ∈ ball G 2 v, f z = g z) :
    SafePairRound.clean G label f v = SafePairRound.clean G label g v := by
  classical
  have root := h v (at_self G 2 v)
  have near (w : V) (hw : G.Adj v w) : f w = g w :=
    h w (mem_biUnion.mpr ⟨w, (mem_step G).mpr (Or.inr hw), at_self G 1 w⟩)
  have two (t w : V) (ht : G.Adj v t) (hw : G.Adj w t) : f w = g w := by
    apply h
    apply mem_biUnion.mpr
    exact ⟨t, (mem_step G).mpr (Or.inr ht), (one G t).symm ▸ (mem_step G).mpr (Or.inr hw.symm)⟩
  have forward (a b : V → Fin k) (hv : a v = b v)
      (h1 : ∀ w, G.Adj v w → a w = b w)
      (h2 : ∀ t w, G.Adj v t → G.Adj w t → a w = b w) :
      SafePairRound.Safe G label a v → SafePairRound.Safe G label b v := by
    intro ha
    constructor
    · intro w hw; rw [← h1 w hw, ← hv]; exact ha.1 w hw
    · intro t ht he w hw hew
      exact ha.2 t ht (he.trans hv.symm) w hw (hew.trans (h2 t w ht hw).symm)
  have iffSafe := Iff.intro (forward f g root near two)
    (forward g f root.symm (fun w hw => (near w hw).symm) (fun t w ht hw => (two t w ht hw).symm))
  simp [SafePairRound.clean, iffSafe, root]
theorem simultaneous_clean_neighborhoods {k : ℕ} [NeZero k] (label : V → V → Fin k)
    (bad : V → (V → Option (Fin k)) → Prop)
    (localTest : ∀ v a b, (∀ w, G.Adj v w → a w = b w) → (bad v a ↔ bad v b))
    (d bound : ℕ) (deg : ∀ v, G.degree v ≤ d)
    (count : ∀ v, Nat.card {f : V → Fin k // bad v (SafePairRound.clean G label f)} ≤ bound)
    (rare : 2 * bound < Fintype.card (V → Fin k))
    (load : 4 * ((d+1)^6 * bound) ≤ Fintype.card (V → Fin k)) :
    ∃ f : V → Fin k, ∀ v, ¬bad v (SafePairRound.clean G label f) := by
  classical
  let events (v : V) := univ.filter (fun f : V → Fin k => bad v (SafePairRound.clean G label f))
  have size (v : V) : (events v).card ≤ bound := by
    have eq : ↥(events v) ≃ {f : V → Fin k // bad v (SafePairRound.clean G label f)} :=
      { toFun := fun f => ⟨f.val,(mem_filter.mp f.property).2⟩
        invFun := fun f => ⟨f.val,mem_filter.mpr ⟨mem_univ _,f.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := Nat.card_congr eq
    rw [Nat.card_eq_fintype_card (α := ↥(events v)), Fintype.card_coe] at hc
    exact hc.trans_le (count v)
  have depends (v : V) : DependsOn (ball G 3 v) (fun f => f ∈ events v) := by
    intro f g h
    simp only [events,mem_filter,mem_univ,true_and]
    apply localTest
    intro w hw
    apply clean_depends_on_two
    intro z hz
    exact h z (mem_biUnion.mpr ⟨w,(mem_step G).mpr (Or.inr hw),hz⟩)
  obtain ⟨f,h⟩ := exists_avoiding_local events (ball G 3) (ball G 6) depends
    (fun _ _ _ apart => separated_supports G apart)
    bound ((d+1)^6) size (ball_size G d deg 6) rare load
  exact ⟨f, fun v hbad => h v (mem_filter.mpr ⟨mem_univ _,hbad⟩)⟩
theorem simultaneous_of_tail {k : ℕ} [NeZero k] (label : V → V → Fin k)
    (bad : V → (V → Option (Fin k)) → Prop)
    (localTest : ∀ v a b, (∀ w, G.Adj v w → a w = b w) → (bad v a ↔ bad v b))
    (d : ℕ) (hd : 1 ≤ d) (deg : ∀ v, G.degree v ≤ d)
    (tail : ∀ v, Nat.card {f : V → Fin k // bad v (SafePairRound.clean G label f)} * (d+1)^8 ≤
      Fintype.card (V → Fin k)) : ∃ f : V → Fin k, ∀ v, ¬bad v (SafePairRound.clean G label f) := by
  let M := Fintype.card (V → Fin k)
  let den := (d+1)^8
  let b := M / den
  have hp : 0 < den := pow_pos (Nat.succ_pos d) _
  have Mpos : 0 < M := Fintype.card_pos
  have hdiv : b * den ≤ M := Nat.div_mul_le_self _ _
  have wide : 4 ≤ (d+1)^2 := by
    calc 4 = 2^2 := by decide
         _ ≤ (d+1)^2 := Nat.pow_le_pow_left (by omega) _
  have hcost : 4 * (d+1)^6 ≤ den := by
    change 4*(d+1)^6 ≤ (d+1)^(6+2)
    rw [pow_add, Nat.mul_comm ((d+1)^6)]
    exact Nat.mul_le_mul_right _ wide
  have budget : 4 * ((d+1)^6 * b) ≤ M := by
    calc _ = b * (4 * (d+1)^6) := by ac_rfl
         _ ≤ b * den := Nat.mul_le_mul_left _ hcost
         _ ≤ M := hdiv
  apply simultaneous_clean_neighborhoods G label bad localTest d b deg _ _ budget
  · intro v; exact (Nat.le_div_iff_mul_le hp).mpr (tail v)
  · by_cases hb : b = 0
    · change 2 * b < M
      simpa only [hb, Nat.mul_zero] using Mpos
    · have hbig : 4 ≤ 4 * (d+1)^6 := by
        simpa using Nat.mul_le_mul_left 4 (show 1 ≤ (d+1)^6 from Nat.succ_le_of_lt (pow_pos (Nat.succ_pos d) _))
      have hless : 2 * b < (4*(d+1)^6) * b := Nat.mul_lt_mul_of_pos_right
        ((by decide : 2 < 4).trans_le hbig) (Nat.pos_of_ne_zero hb)
      rw [Nat.mul_assoc] at hless
      exact hless.trans_le budget
end MolloyReed.LocalAvoidance
end
section
namespace MolloyReed.SimultaneousSeed
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def edgeLabel {d : ℕ} (e : G.edgeSet → Fin (d+1)) (u w : V) : Fin (d+1) :=
  if h : G.Adj u w then e ⟨s(u,w), (G.mem_edgeSet).mpr h⟩ else 0
omit [Fintype V] [DecidableEq V] in
theorem edgeLabel_symm {d : ℕ} (e : G.edgeSet → Fin (d+1)) (u w : V)
    (h : G.Adj u w) : edgeLabel G e u w = edgeLabel G e w u := by
  simp only [edgeLabel, dif_pos h, dif_pos h.symm]
  exact congrArg e (Subtype.ext Sym2.eq_swap)
omit [Fintype V] in
theorem edgeLabel_proper {d : ℕ} (e : G.edgeSet → Fin (d+1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b)
    (u w z : V) (hw : G.Adj u w) (hz : G.Adj u z)
    (same : edgeLabel G e u w = edgeLabel G e u z) : w = z := by
  by_contra ne
  apply he ⟨s(u,w), hw⟩ ⟨s(u,z), hz⟩
    (fun h => ne (Sym2.congr_right.mp (congrArg Subtype.val h)))
    ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  simpa only [edgeLabel, dif_pos hw, dif_pos hz] using same
theorem reserve_at_center {d : ℕ} (v : V) (degree : G.degree v ≤ d)
    (c p : V → Option (Fin (d+1))) (kept : PersistentReserve.Extends c p) :
    d - G.degree v + 1 + (PersistentReserve.repeated (G.neighborFinset v) c).card ≤
      {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  classical
  let N := G.neighborFinset v
  let H := PersistentReserve.holes N c
  let U := PersistentReserve.used N c
  have used_le : U.card ≤ (N \ H).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun a x => c x = some a)
    · intro a ha
      obtain ⟨x,hx,hc⟩ := PersistentReserve.mem_used.mp ha
      exact ⟨x, mem_sdiff.mpr ⟨hx,fun h => by simpa [hc] using (mem_filter.mp h).2⟩,hc⟩
    · intro x _ a ha b hb
      exact Option.some.inj (ha.2.symm.trans hb.2)
  have size := Finset.card_sdiff_add_card_eq_card
    (show H ⊆ N from Finset.filter_subset _ _)
  have hn : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have rep := PersistentReserve.repeated_le_surplus N c
  change (PersistentReserve.repeated N c).card ≤ (N \ H).card - U.card at rep
  have fresh := PersistentReserve.fresh_lower_bound N c p kept
  rw [Fintype.card_fin] at fresh
  have missing : {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard =
      (univ \ PersistentReserve.used N p).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp [PersistentReserve.mem_used,N]
  rw [missing]
  change d - G.degree v + 1 + (PersistentReserve.repeated N c).card ≤ _
  apply le_trans _ fresh
  change _ ≤ d+1 - (U.card + H.card)
  omega
end MolloyReed.SimultaneousSeed
end
section
namespace MolloyReed.BlankPairTail
open Finset Filter Work.Deep.Conc SafePairRound BlankPairWitness
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
variable (P : V → Fin k → Prop)
private theorem mean_gap (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v : V) :
    (mass G P v : ℝ) / (2^60*k^2) ≤
      expect (fun f : V → Fin k => ((heard G P v f).card : ℝ)) -
      expect (fun f => ((tainted G label P v f).card : ℝ)) := by
  classical
  let : NeZero k := ⟨by omega⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN : 0 < (Fintype.card (V → Fin k) : ℝ) := by positivity
  have h := BlankPairWitness.first_moment G label P v hk deg symm proper
  have h' : (mass G P v : ℝ) * (Fintype.card (V → Fin k) : ℝ) ≤
      (2^60 * (k:ℝ)^2) * ∑ f : V → Fin k, (((heard G P v f).card - (tainted G label P v f).card : ℕ) : ℝ) := by
    exact_mod_cast h
  have sub (f : V → Fin k) : (tainted G label P v f).card ≤ (heard G P v f).card :=
    card_le_card (tainted_sub G label P v f)
  simp_rw [Nat.cast_sub (sub _)] at h'
  rw [Finset.sum_sub_distrib] at h'
  unfold Work.Deep.Conc.expect
  rw [← sub_div]
  apply (div_le_div_iff₀ (by positivity) hN).mpr
  simpa only [mul_comm (2^60 * (k:ℝ)^2)] using h'
theorem actual_failure_count (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v : V) (b : ℝ) (R : ℕ) (hR : (R:ℝ) ≤ b*k)
    (density : 3*b*k ≤ (mass G P v : ℝ)/(2^60*k^2))
    (cutoff : 100*Real.sqrt (3*(k:ℝ)) < b*k)
    (small : 8*Real.exp (-(b^2/192)*k)*(k:ℝ)^8 ≤ 1) :
    Nat.card {f : V → Fin k //
      (keptColors G P v (clean G label f)).card < R}
      * k^8 ≤ Fintype.card (V → Fin k) := by
  classical
  let : NeZero k := ⟨by omega⟩
  have kpos : 0 < k := by omega
  have kpos' : 0 < (k:ℝ) := by exact_mod_cast kpos
  let X (f : V → Fin k) : ℝ := (heard G P v f).card
  let Y (f : V → Fin k) : ℝ := (tainted G label P v f).card
  let A (f : V → Fin k) := (keptColors G P v (clean G label f)).card < R
  let B (f : V → Fin k) := b*k ≤ |X f - expect X|
  let C (f : V → Fin k) := b*k ≤ |Y f - expect Y|
  let N := Fintype.card (V → Fin k)
  have npos : 0 < (N:ℝ) := by dsimp [N]; positivity
  have diff : 3*b*k ≤ expect X - expect Y := density.trans (mean_gap G label P hk deg symm proper v)
  have incl : univ.filter A ⊆ univ.filter B ∪ univ.filter C := by
    intro f hf
    have h := (mem_filter.mp hf).2
    by_contra hno
    have hB : ¬B f := fun hh => hno (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have hC : ¬C f := fun hh => hno (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have low := (abs_lt.mp (lt_of_not_ge hB)).1
    have high := (abs_lt.mp (lt_of_not_ge hC)).2
    have loss := (kept_lower G label P v f).trans_lt h
    have le : (tainted G label P v f).card ≤ (heard G P v f).card :=
      card_le_card (tainted_sub G label P v f)
    have loss' : (((heard G P v f).card - (tainted G label P v f).card : ℕ) : ℝ) < R := by
      exact_mod_cast loss
    rw [Nat.cast_sub le] at loss'
    change X f - Y f < R at loss'
    linarith
  have cardbound := (card_le_card incl).trans (Finset.card_union_le ..)
  have hb (f : V → Fin k) : (heard G P v f).card ≤ k := by simpa using card_le_univ (heard G P v f)
  have hc (f : V → Fin k) : (tainted G label P v f).card ≤ k := by simpa using card_le_univ (tainted G label P v f)
  have hB := SafeConcentration.score_tail kpos (fun f => (heard G P v f).card) hb (by
    intro f
    obtain ⟨J,s,keep⟩ := heard_certificate G P v f
    refine ⟨J,by have := hb f; omega,?_⟩
    intro g
    have := keep g
    omega) (b*k) cutoff
  have hC := SafeConcentration.score_tail kpos (fun f => (tainted G label P v f).card) hc (by
    intro f
    obtain ⟨J,s,keep⟩ := tainted_certificate G label P v proper f
    exact ⟨J,by have := hc f; omega,keep⟩) (b*k) cutoff
  change prob {f | B f} ≤ _ at hB
  change prob {f | C f} ≤ _ at hC
  rw [SafeConcentration.probability_as_count] at hB hC
  have exp_eq : -(b*(k:ℝ))^2 / (192*k) = -(b^2/192)*k := by
    field_simp
  rw [exp_eq] at hB hC
  have bnd : ((univ.filter A).card : ℝ) / N ≤ 8*Real.exp (-(b^2/192)*k) := by
    calc
      _ ≤ (((univ.filter B).card : ℝ)+(univ.filter C).card)/N := by
        apply div_le_div_of_nonneg_right _ npos.le
        exact_mod_cast cardbound
      _ ≤ _ := by rw [add_div]; linarith
  have total : ((univ.filter A).card : ℝ)*(k:ℝ)^8 ≤ N := by
    have h := (div_le_iff₀ npos).mp bnd
    calc
      _ ≤ (8*Real.exp (-(b^2/192)*k)*N)*(k:ℝ)^8 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (8*Real.exp (-(b^2/192)*k)*(k:ℝ)^8)*N := by ring
      _ ≤ N := by simpa using mul_le_mul_of_nonneg_right small npos.le
  change Nat.card {f // A f} * k^8 ≤ N
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast total
theorem eventually_actual_failure_count {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k),
      (∀ z, G.degree z ≤ k) →
      (∀ z t, G.Adj z t → label z t = label t z) →
      (∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y) →
      ∀ (v : V) (P : V → Fin k → Prop), ∀ (R : ℕ), (R:ℝ) ≤ δ / (3*2^60) * k →
      δ*(k:ℝ)^3 ≤ (mass G P v : ℝ) →
      Nat.card {f : V → Fin k //
        (keptColors G P v (clean G label f)).card < R}
        * k^8 ≤ Fintype.card (V → Fin k) := by
  have hb : 0 < δ / (3*2^60) := by positivity
  filter_upwards [SparseTail.eventually_tail_regime hb,eventually_ge_atTop 12] with k hs hk
  intro W _ _ H _ edge deg symm proper v mask R hR dense
  apply actual_failure_count H edge mask hk deg symm proper v (δ/(3*2^60)) R hR _ hs.1 hs.2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = δ*(k:ℝ)^3 := by ring
    _ ≤ _ := dense
end MolloyReed.BlankPairTail
end
section
namespace MolloyReed.DenseGeometry
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def deficit (A : Finset V) := ∑ x ∈ A, (A \ G.neighborFinset x).card
end MolloyReed.DenseGeometry
end
section
namespace MolloyReed.DenseSparseCoverage
open Finset DenseGeometry SafePairRound
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem pair_mem {v x y : V} (hne : x ≠ y) :
    ({x,y} : Finset V) ∈ nonedges G v ↔
    x ∈ G.neighborFinset v ∧ y ∈ G.neighborFinset v ∧ ¬G.Adj x y := by
  classical
  rw [nonedges, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,_⟩,hi⟩
    exact ⟨hs (by simp), hs (by simp), hi x (by simp) y (by simp)⟩
  · rintro ⟨hx,hy,hxy⟩
    refine ⟨⟨?_, by simp [hne]⟩, ?_⟩
    · intro z hz
      rcases (by simpa using hz : z=x ∨ z=y) with rfl | rfl <;> assumption
    · intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl
      · exact hxy
      · exact fun h => hxy h.symm
      · exact G.irrefl
end MolloyReed.DenseSparseCoverage
end
section
namespace MolloyReed.OverlaySeed
open Finset SparseBatches IndependentExtension
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def overlay (old core : V → Option C) (x : V) : Option C := by
  classical
  exact match core x with
    | some a => some a
    | none => if ∃ y a, G.Adj x y ∧ core y = some a ∧ old x = some a then none else old x
omit [DecidableEq V] in
theorem colored_iff (old core : V → Option C) (x : V) (a : C) :
    overlay G old core x = some a ↔ core x = some a ∨
      (core x = none ∧ old x = some a ∧ ∀ y, G.Adj x y → core y ≠ some a) := by
  classical
  cases h : core x with
  | some b => simp [overlay,h]
  | none =>
    cases o : old x with
    | none => simp [overlay,h,o]
    | some b =>
      by_cases eq : b = a
      · subst b
        by_cases bad : ∃ y, G.Adj x y ∧ core y = some a <;> simp_all [overlay]
      · by_cases bad : ∃ y, G.Adj x y ∧ core y = some b <;> simp_all [overlay]
theorem proper (old core : V → Option C) (ho : ProperPartial G old) (hc : ProperPartial G core) :
    ProperPartial G (overlay G old core) := by
  intro x y a edge hx hy
  rcases (colored_iff G old core x a).mp hx with h₁ | ⟨_,h₁,n₁⟩ <;>
    rcases (colored_iff G old core y a).mp hy with h₂ | ⟨_,h₂,n₂⟩
  · exact hc x y a edge h₁ h₂
  · exact n₂ x edge.symm h₁
  · exact n₁ y edge h₂
  · exact ho x y a edge h₁ h₂
theorem incoming_bound (old core : V → Option C) (e : G.edgeSet → C) (t : V) :
    (incoming G e (overlay G old core) t).card ≤ (incoming G e old t).card + (incoming G e core t).card := by
  classical
  have sub : incoming G e (overlay G old core) t ⊆ incoming G e old t ∪ incoming G e core t := by
    intro x hx
    obtain ⟨hm,matchColor⟩ := mem_filter.mp hx
    have adj := (G.mem_neighborFinset t x).mp hm
    let a := e ⟨s(t,x),G.mem_edgeSet.mpr adj⟩
    have eq : edgeColorAt G e t x = some a := by simp [edgeColorAt,adj,a]
    rcases (colored_iff G old core x a).mp (matchColor.trans eq) with hd | hs
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hd.trans eq.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs.2.1.trans eq.symm⟩)
  exact (card_le_card sub).trans (card_union_le _ _)
end MolloyReed.OverlaySeed
end
section
namespace MolloyReed.MixedExtensionClean
open Finset SafePairRound PersistentReserve
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
private def withIsolate : SimpleGraph (Option V) where
  Adj u v := ∃ x y, u = some x ∧ v = some y ∧ G.Adj x y
  symm := ⟨by rintro u v ⟨x,y,rfl,rfl,h⟩; exact ⟨y,x,rfl,rfl,h.symm⟩⟩
  loopless := ⟨by rintro u ⟨x,y,rfl,h,adj⟩; cases Option.some.inj h; exact G.irrefl adj⟩
theorem single_unique_probability (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v x : V) (a : Fin k) :
    Fintype.card (V → Fin k) ≤ 2^60*k *
      (univ.filter (fun f : V → Fin k => clean G label f x = some a ∧
        ∀ z, G.Adj v z → f z = a → z = x)).card := by
  classical
  let H := withIsolate G
  let L : Option V → Option V → Fin k := fun u v => match u,v with
    | some z,some w => label z w
    | _,_ => a
  have ds (z : Option V) : H.degree z ≤ k := by
    rw [←H.card_neighborFinset_eq_degree]
    cases z with
    | none =>
      have eq : H.neighborFinset none = ∅ := by
        ext w
        rw [H.mem_neighborFinset]
        simp [H,withIsolate]
      simp [eq]
    | some z =>
      have eq : H.neighborFinset (some z) = (G.neighborFinset z).image some := by
        ext w
        rw [H.mem_neighborFinset]
        cases w <;> simp [H,withIsolate]
      exact eq ▸ card_image_le.trans (by simpa using deg z)
  have sy : ∀ z t, H.Adj z t → L z t = L t z := by
    rintro z t ⟨u,v,rfl,rfl,h⟩
    exact symm u v h
  have pr : ∀ z u v, H.Adj z u → H.Adj z v → L z u = L z v → u = v := by
    rintro z u v ⟨z',u',rfl,rfl,hu⟩ ⟨z'',v',eq,rfl,hv⟩ he
    cases Option.some.inj eq
    exact congrArg some (proper z' u' v' hu hv he)
  let E := pairEvent H L (some v) (some x) none a
  let A := univ.filter (fun f : V → Fin k => clean G label f x = some a ∧
    ∀ z, G.Adj v z → f z = a → z = x)
  have count := safe_pair_probability H L hk ds sy pr (some v) (some x) none a (by simp)
    (by simp [H,withIsolate])
  have image : E.card ≤ A.card := by
    apply card_le_card_of_injOn (fun f z => f (some z))
    · intro f hf
      obtain ⟨hc,_,only⟩ := (mem_filter.mp hf).2
      obtain ⟨safe,color⟩ := (clean_eq_some H L).mp hc
      refine mem_filter.mpr ⟨mem_univ _,(clean_eq_some G label).mpr ⟨⟨?_,?_⟩,color⟩,?_⟩
      · intro w hw
        exact safe.1 (some w) ⟨x,w,rfl,rfl,hw⟩
      · intro t hxt eq w hwt hit
        exact Option.some.inj (safe.2 (some t) ⟨x,t,rfl,rfl,hxt⟩ eq
          (some w) ⟨w,t,rfl,rfl,hwt⟩ hit)
      · intro w hw he
        simpa using only (some w) ⟨v,w,rfl,rfl,hw⟩ he
    · intro f hf g hg he
      funext z
      cases z with
      | some v => exact congrFun he v
      | none =>
        have fx := ((clean_eq_some H L).mp (mem_filter.mp hf).2.2.1).2
        have gx := ((clean_eq_some H L).mp (mem_filter.mp hg).2.2.1).2
        exact fx.trans gx.symm
  have initial : k^Fintype.card V * k ≤ 2^60*k^2*E.card := by
    simpa [E,Fintype.card_option,pow_succ] using count
  have bound : k^Fintype.card V * k ≤ (2^60*k*A.card)*k := calc
    _ ≤ 2^60*k^2*E.card := initial
    _ ≤ 2^60*k^2*A.card := Nat.mul_le_mul_left _ image
    _ = _ := by ring
  simpa only [Fintype.card_fun,Fintype.card_fin] using Nat.le_of_mul_le_mul_right bound (by omega)
section Surplus
variable {W C : Type*} [DecidableEq W] [DecidableEq C]
end Surplus
end MolloyReed.MixedExtensionClean
end
section
namespace MolloyReed.MixedExtensionWitness
open Finset SafePairRound SafeWitness
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
variable (P : V → Fin k → Prop)
noncomputable def heard (f : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x, P x a ∧ f x = a)
noncomputable def tainted (f : V → Fin k) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x, P x a ∧ f x = a ∧ ¬Safe G label f x)
noncomputable def keptColors (old : V → Option (Fin k)) : Finset (Fin k) :=
  univ.filter (fun a => ∃ x, P x a ∧ old x = some a)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem tainted_sub (f : V → Fin k) : tainted G label P f ⊆ heard P f := by
  intro a ha
  obtain ⟨x,h,eq,_⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,x,h,eq⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem protected_lower (f : V → Fin k) :
    (heard P f).card - (tainted G label P f).card ≤ (keptColors P (clean G label f)).card := by
  rw [←card_sdiff_of_subset (tainted_sub G label P f)]
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,eq⟩ := (mem_filter.mp (mem_sdiff.mp ha).1).2
  refine mem_filter.mpr ⟨mem_univ _,x,hx,(clean_eq_some G label).mpr ⟨?_,eq⟩⟩
  by_contra bad
  exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,x,hx,eq,bad⟩)
theorem heard_certificate (f : V → Fin k) :
    ∃ J : Finset V, J.card ≤ (heard P f).card ∧
      ∀ g, (heard P f).card ≤ (heard P g).card + (J.filter (fun i => f i ≠ g i)).card := by
  classical
  let A := heard P f
  have sources (a : A) : ∃ x, P x a.val ∧ f x = a.val := (mem_filter.mp a.property).2
  choose x hp fx using sources
  let cert (a : A) : Finset V := {x a}
  have overlap (i : V) : (univ.filter (fun a => i ∈ cert a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have eq : x a = x b := (mem_singleton.mp (mem_filter.mp ha).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hb).2)
    exact Subtype.ext ((fx a).symm.trans ((congrArg f eq).trans (fx b)))
  have stable (a : A) (g) (keep : ∀ i ∈ cert a, f i = g i) : a.val ∈ heard P g :=
    mem_filter.mpr ⟨mem_univ _,x a,hp a,(keep _ (mem_singleton_self _)).symm.trans (fx a)⟩
  simpa only [one_mul,mul_one] using pack_witness (heard P) f cert 1 1
    (fun _ => (card_singleton _).le) overlap stable
theorem tainted_certificate
    (proper : ∀ x t t', G.Adj x t → G.Adj x t' → label x t = label x t' → t = t')
    (f : V → Fin k) :
    ∃ J : Finset V, J.card ≤ (tainted G label P f).card * 2 ∧
      ∀ g, (tainted G label P f).card ≤ (tainted G label P g).card +
        2 * (J.filter (fun t => f t ≠ g t)).card := by
  classical
  let A := tainted G label P f
  have sources (a : A) : ∃ x, P x a.val ∧ f x = a.val ∧ ¬Safe G label f x :=
    (mem_filter.mp a.property).2
  choose x hp fx unsafeX using sources
  let S (t : V) := univ.filter (fun w => G.Adj w t ∧ label w t = f w)
  have recv {w t t'} (h : w ∈ S t) (h' : w ∈ S t') : t = t' := by
    obtain ⟨a, e⟩ := (mem_filter.mp h).2
    obtain ⟨a', e'⟩ := (mem_filter.mp h').2
    exact proper w t t' a a' (e.trans e'.symm)
  obtain ⟨buddy, bmem, bne, binj⟩ := receiver_buddies S recv
  have blocker (a : A) : ∃ z, (G.Adj (x a) z ∧ f z = f (x a)) ∨
      (∃ t, x a ∈ S t ∧ z = buddy t (x a) ∧ z ∈ S t ∧ z ≠ x a) := by
    by_cases good : ∀ w, G.Adj (x a) w → f w ≠ f (x a)
    · have failed : ¬(∀ t, G.Adj (x a) t → label (x a) t = f (x a) →
          ∀ w, G.Adj w t → label w t = f w → w = x a) := fun h => unsafeX a ⟨good,h⟩
      push Not at failed
      obtain ⟨t, hxt, hxe, w, hwt, hwe, ne⟩ := failed
      have hx : x a ∈ S t := mem_filter.mpr ⟨mem_univ _, hxt, hxe⟩
      have hw : w ∈ S t := mem_filter.mpr ⟨mem_univ _, hwt, hwe⟩
      have two : 2 ≤ (S t).card := by
        have h : ({w,x a} : Finset V) ⊆ S t := insert_subset hw (singleton_subset_iff.mpr hx)
        simpa [ne] using Finset.card_le_card h
      exact ⟨buddy t (x a), Or.inr ⟨t, hx, rfl, bmem _ _ hx, bne _ _ two hx⟩⟩
    · push Not at good
      obtain ⟨w, hw, eq⟩ := good
      exact ⟨w, Or.inl ⟨hw, eq⟩⟩
  choose z hz using blocker
  let cert (a : A) : Finset V := {x a, z a}
  have other {a : A} {w : V} (in_cert : w ∈ cert a) (off : f w ≠ a.val) :
      ∃ t, x a ∈ S t ∧ w = buddy t (x a) := by
    simp only [cert, mem_insert, mem_singleton] at in_cert
    rcases in_cert with eq | eq
    · exact (off (eq ▸ fx a)).elim
    · rcases hz a with h | ⟨t, ht, eq', _, _⟩
      · exact (off ((congrArg f eq).trans (h.2.trans (fx a)))).elim
      · exact ⟨t, ht, eq.trans eq'⟩
  have overlap (w : V) : (univ.filter (fun a => w ∈ cert a)).card ≤ 2 := by
    let standard := univ.filter (fun a : A => f w = a.val)
    let auxiliary := univ.filter (fun a : A => w ∈ cert a ∧ f w ≠ a.val)
    have a1 : standard.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact Subtype.ext ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    have a2 : auxiliary.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨t, ht, h⟩ := other (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
      obtain ⟨t', ht', h'⟩ := other (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2
      have same := binj t (x a) t' (x b) ht ht' (h.symm.trans h')
      exact Subtype.ext ((fx a).symm.trans ((congrArg f same).trans (fx b)))
    have sub : univ.filter (fun a => w ∈ cert a) ⊆ standard ∪ auxiliary := by
      intro a ha
      by_cases h : f w = a.val
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2, h⟩)
    have total := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  have stable (a : A) (g) (hg : ∀ w ∈ cert a, f w = g w) : a.val ∈ tainted G label P g := by
    have hx := hg (x a) (by simp [cert])
    have hzb := hg (z a) (by simp [cert])
    refine mem_filter.mpr ⟨mem_univ _,x a,hp a,hx.symm.trans (fx a),?_⟩
    intro safe
    rcases hz a with h | ⟨t, hxt, _, hzt, ne⟩
    · exact safe.1 (z a) h.1 (hzb.symm.trans (h.2.trans hx))
    · obtain ⟨ax', e⟩ := (mem_filter.mp hxt).2
      obtain ⟨az', e'⟩ := (mem_filter.mp hzt).2
      exact ne (safe.2 t ax' (e.trans hx) (z a) az' (e'.trans hzb))
  exact pack_witness (tainted G label P) f cert 2 2 (fun _ => card_le_two) overlap stable
noncomputable def mass := ∑ a : Fin k, (univ.filter (fun x : V => P x a)).card
theorem first_moment (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v : V) (near : ∀ x a, P x a → G.Adj v x) :
    mass P * Fintype.card (V → Fin k) ≤ 2^60*k *
      ∑ f : V → Fin k, ((heard P f).card - (tainted G label P f).card) := by
  classical
  let E (a : Fin k) := univ.filter (fun x : V => P x a)
  let W (a : Fin k) (x : V) := univ.filter (fun f : V → Fin k => clean G label f x = some a ∧
    ∀ z, G.Adj v z → f z = a → z = x)
  let R (a : Fin k) (f : V → Fin k) := a ∈ heard P f \ tainted G label P f
  have row (a : Fin k) : (E a).card * Fintype.card (V → Fin k) ≤
      2^60*k*(univ.bipartiteAbove R a).card := by
    have dis : (E a : Set V).PairwiseDisjoint (W a) := by
      intro x hx y hy ne
      apply disjoint_left.mpr
      intro f hfx hfy
      obtain ⟨c,only⟩ := (mem_filter.mp hfx).2
      have yy := ((clean_eq_some G label).mp (mem_filter.mp hfy).2.1).2
      exact ne (only _ (near y a (mem_filter.mp hy).2) yy).symm
    calc
      _ = ∑ _x ∈ E a, Fintype.card (V → Fin k) := by simp
      _ ≤ ∑ x ∈ E a, 2^60*k*(W a x).card :=
        sum_le_sum (fun x _ => MixedExtensionClean.single_unique_probability G label hk deg symm proper v x a)
      _ = 2^60*k*((E a).biUnion (W a)).card := by rw [card_biUnion dis,mul_sum]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left _ (card_le_card ?_)
        intro f hf
        obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hf
        obtain ⟨c,only⟩ := (mem_filter.mp hf).2
        obtain ⟨safe,eq⟩ := (clean_eq_some G label).mp c
        apply (mem_bipartiteAbove R).mpr
        refine ⟨mem_univ _,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,(mem_filter.mp hx).2,eq⟩,?_⟩⟩
        intro bad
        obtain ⟨y,hy,fy,badSource⟩ := (mem_filter.mp bad).2
        exact badSource (only y (near y a hy) fy ▸ safe)
  have col (f : V → Fin k) :
      (univ.bipartiteBelow R f).card = (heard P f).card-(tainted G label P f).card := by
    have eq : univ.bipartiteBelow R f = heard P f \ tainted G label P f := by ext a; simp [R]
    rw [eq,card_sdiff_of_subset (tainted_sub G label P f)]
  calc
    _ = ∑ a : Fin k, (E a).card * Fintype.card (V → Fin k) := by rw [←sum_mul]; rfl
    _ ≤ ∑ a : Fin k, 2^60*k*(univ.bipartiteAbove R a).card := sum_le_sum (fun a _ => row a)
    _ = _ := by rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]; simp_rw [col]
end MolloyReed.MixedExtensionWitness
end
section
namespace MolloyReed.MixedExtensionSeed
open Finset Filter Work.Deep.Conc SafePairRound MixedExtensionWitness
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k)
variable (P : V → Fin k → Prop)
private theorem mean_gap (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v : V) (near : ∀ x a, P x a → G.Adj v x) :
    (mass P : ℝ) / (2^60*k) ≤
      expect (fun f : V → Fin k => ((heard P f).card : ℝ)) -
      expect (fun f => ((tainted G label P f).card : ℝ)) := by
  classical
  let : NeZero k := ⟨by omega⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hN : 0 < (Fintype.card (V → Fin k) : ℝ) := by positivity
  have h := first_moment G label P hk deg symm proper v near
  have h' : (mass P : ℝ) * (Fintype.card (V → Fin k) : ℝ) ≤
      (2^60 * (k:ℝ)) * ∑ f : V → Fin k, (((heard P f).card - (tainted G label P f).card : ℕ) : ℝ) := by
    exact_mod_cast h
  have sub (f : V → Fin k) : (tainted G label P f).card ≤ (heard P f).card :=
    card_le_card (tainted_sub G label P f)
  simp_rw [Nat.cast_sub (sub _)] at h'
  rw [Finset.sum_sub_distrib] at h'
  unfold Work.Deep.Conc.expect
  rw [← sub_div]
  apply (div_le_div_iff₀ (by positivity) hN).mpr
  simpa only [mul_comm (2^60 * (k:ℝ))] using h'
theorem actual_failure_count (hk : 12 ≤ k) (deg : ∀ z, G.degree z ≤ k)
    (symm : ∀ z t, G.Adj z t → label z t = label t z)
    (proper : ∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y)
    (v : V) (near : ∀ x a, P x a → G.Adj v x) (b : ℝ) (R : ℕ) (hR : (R:ℝ) ≤ b*k)
    (density : 3*b*k ≤ (mass P : ℝ)/(2^60*k))
    (cutoff : 100*Real.sqrt (3*(k:ℝ)) < b*k)
    (small : 8*Real.exp (-(b^2/192)*k)*(k:ℝ)^8 ≤ 1) :
    Nat.card {f : V → Fin k //
      (keptColors P (clean G label f)).card < R}
      * k^8 ≤ Fintype.card (V → Fin k) := by
  classical
  let : NeZero k := ⟨by omega⟩
  have kpos : 0 < k := by omega
  have kpos' : 0 < (k:ℝ) := by exact_mod_cast kpos
  let X (f : V → Fin k) : ℝ := (heard P f).card
  let Y (f : V → Fin k) : ℝ := (tainted G label P f).card
  let A (f : V → Fin k) := (keptColors P (clean G label f)).card < R
  let B (f : V → Fin k) := b*k ≤ |X f - expect X|
  let C (f : V → Fin k) := b*k ≤ |Y f - expect Y|
  let N := Fintype.card (V → Fin k)
  have npos : 0 < (N:ℝ) := by dsimp [N]; positivity
  have diff : 3*b*k ≤ expect X - expect Y := density.trans (mean_gap G label P hk deg symm proper v near)
  have incl : univ.filter A ⊆ univ.filter B ∪ univ.filter C := by
    intro f hf
    have h := (mem_filter.mp hf).2
    by_contra hno
    have hB : ¬B f := fun hh => hno (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have hC : ¬C f := fun hh => hno (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have low := (abs_lt.mp (lt_of_not_ge hB)).1
    have high := (abs_lt.mp (lt_of_not_ge hC)).2
    have loss := (protected_lower G label P f).trans_lt h
    have le : (tainted G label P f).card ≤ (heard P f).card :=
      card_le_card (tainted_sub G label P f)
    have loss' : (((heard P f).card - (tainted G label P f).card : ℕ) : ℝ) < R := by
      exact_mod_cast loss
    rw [Nat.cast_sub le] at loss'
    change X f - Y f < R at loss'
    linarith
  have cardbound := (card_le_card incl).trans (Finset.card_union_le ..)
  have hb (f : V → Fin k) : (heard P f).card ≤ k := by simpa using card_le_univ (heard P f)
  have hc (f : V → Fin k) : (tainted G label P f).card ≤ k := by simpa using card_le_univ (tainted G label P f)
  have hB := SafeConcentration.score_tail kpos (fun f => (heard P f).card) hb (by
    intro f
    obtain ⟨J,s,keep⟩ := heard_certificate P f
    refine ⟨J,by have := hb f; omega,?_⟩
    intro g
    have := keep g
    omega) (b*k) cutoff
  have hC := SafeConcentration.score_tail kpos (fun f => (tainted G label P f).card) hc (by
    intro f
    obtain ⟨J,s,keep⟩ := tainted_certificate G label P proper f
    exact ⟨J,by have := hc f; omega,keep⟩) (b*k) cutoff
  change prob {f | B f} ≤ _ at hB
  change prob {f | C f} ≤ _ at hC
  rw [SafeConcentration.probability_as_count] at hB hC
  have exp_eq : -(b*(k:ℝ))^2 / (192*k) = -(b^2/192)*k := by
    field_simp
  rw [exp_eq] at hB hC
  have bnd : ((univ.filter A).card : ℝ) / N ≤ 8*Real.exp (-(b^2/192)*k) := by
    calc
      _ ≤ (((univ.filter B).card : ℝ)+(univ.filter C).card)/N := by
        apply div_le_div_of_nonneg_right _ npos.le
        exact_mod_cast cardbound
      _ ≤ _ := by rw [add_div]; linarith
  have total : ((univ.filter A).card : ℝ)*(k:ℝ)^8 ≤ N := by
    have h := (div_le_iff₀ npos).mp bnd
    calc
      _ ≤ (8*Real.exp (-(b^2/192)*k)*N)*(k:ℝ)^8 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (8*Real.exp (-(b^2/192)*k)*(k:ℝ)^8)*N := by ring
      _ ≤ N := by simpa using mul_le_mul_of_nonneg_right small npos.le
  change Nat.card {f // A f} * k^8 ≤ N
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast total
theorem eventually_actual_failure_count {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → Fin k),
      (∀ z, G.degree z ≤ k) →
      (∀ z t, G.Adj z t → label z t = label t z) →
      (∀ z x y, G.Adj z x → G.Adj z y → label z x = label z y → x = y) →
      ∀ (v : V) (P : V → Fin k → Prop), (∀ x a, P x a → G.Adj v x) → ∀ (R : ℕ), (R:ℝ) ≤ δ / (3*2^60) * k →
      δ*(k:ℝ)^2 ≤ (mass P : ℝ) →
      Nat.card {f : V → Fin k //
        (keptColors P (clean G label f)).card < R}
        * k^8 ≤ Fintype.card (V → Fin k) := by
  have hb : 0 < δ / (3*2^60) := by positivity
  filter_upwards [SparseTail.eventually_tail_regime hb,eventually_ge_atTop 12] with k hs hk
  intro W _ _ H _ edge deg symm proper v mask near R hR dense
  apply actual_failure_count H edge mask hk deg symm proper v near (δ/(3*2^60)) R hR _ hs.1 hs.2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = δ*(k:ℝ)^2 := by ring
    _ ≤ _ := dense
end MolloyReed.MixedExtensionSeed
end
section
namespace MolloyReed.ConflictTransversal
open Finset
variable {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]
variable (L : U → Finset C) (bad : U → C → Finset (U × C))
private noncomputable def good (s : Finset U) : Finset ((u : U) → L u) := by
  classical
  exact univ.filter (fun f => ∀ u ∈ s, ∀ v ∈ s, (v, (f v).val) ∉ bad u (f u).val)
private lemma mem_good {s : Finset U} {f : (u : U) → L u} :
    f ∈ good L bad s ↔ ∀ u ∈ s, ∀ v ∈ s, (v, (f v).val) ∉ bad u (f u).val := by
  classical
  simp [good]
private noncomputable def fixed (s : Finset U) (u : U) (a : C) (p : U × C) :
    Finset ((u : U) → L u) := by
  classical
  exact (good L bad s).filter fun f => (f u).val = a ∧ (f p.1).val = p.2
private lemma count_fixed (s : Finset U) (u : U) (a : C) (v : U) (b : C)
    (hu : u ∉ s) (hvu : v ≠ u) :
    (fixed L bad s u a (v,b)).card * (L u).card * (L v).card ≤ (good L bad (s.erase v)).card := by
  classical
  let write (z : ((fixed L bad s u a (v,b)) × L u) × L v) : (i : U) → L i :=
    Function.update (Function.update z.1.1.val u z.1.2) v z.2
  have hg (z : ((fixed L bad s u a (v,b)) × L u) × L v) :
      write z ∈ good L bad (s.erase v) := by
    apply (mem_good L bad).mpr
    intro x hx y hy
    obtain ⟨hxv,hxs⟩ := mem_erase.mp hx
    obtain ⟨hyv,hys⟩ := mem_erase.mp hy
    have hxu : x ≠ u := fun h => hu (h ▸ hxs)
    have hyu : y ≠ u := fun h => hu (h ▸ hys)
    simpa [write, Function.update_of_ne hxv, Function.update_of_ne hyv,
      Function.update_of_ne hxu, Function.update_of_ne hyu] using
      (mem_good L bad).mp (mem_filter.mp z.1.1.property).1 x hxs y hys
  let lift (z : ((fixed L bad s u a (v,b)) × L u) × L v) : good L bad (s.erase v) :=
    ⟨_,hg z⟩
  have hinj : Function.Injective lift := by
    intro x y heq
    have h (i : U) : write x i = write y i := congrFun (congrArg Subtype.val heq) i
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        by_cases hiu : i = u
        · subst i
          exact Subtype.ext ((mem_filter.mp x.1.1.property).2.1.trans
            (mem_filter.mp y.1.1.property).2.1.symm)
        by_cases hiv : i = v
        · subst i
          exact Subtype.ext ((mem_filter.mp x.1.1.property).2.2.trans
            (mem_filter.mp y.1.1.property).2.2.symm)
        simpa [write, Function.update_of_ne hiu, Function.update_of_ne hiv] using h i
      · simpa [write, Function.update_of_ne (Ne.symm hvu)] using h u
    · simpa [write] using h v
  have hc := Fintype.card_le_of_injective lift hinj
  simpa only [Fintype.card_prod, Fintype.card_coe] using hc
theorem exists_selection {t : ℕ} (ht : 0 < t)
    (hlist : ∀ u, 4*t ≤ (L u).card)
    (hdeg : ∀ u a, a ∈ L u → (bad u a).card ≤ t)
    (other : ∀ u a, ∀ p ∈ bad u a, p.1 ≠ u)
    (symm : ∀ u a v b, (v,b) ∈ bad u a → (u,a) ∈ bad v b) :
    ∃ f : U → C, (∀ u, f u ∈ L u) ∧ ∀ u v, (v, f v) ∉ bad u (f u) := by
  classical
  let g (s : Finset U) := (good L bad s).card
  have step (n : ℕ) : ∀ s : Finset U, s.card = n → ∀ u ∉ s, g s ≤ 2 * g (insert u s) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs u hu
      let F (a : C) := (bad u a).biUnion (fixed L bad s u a)
      have cover : good L bad s ⊆ good L bad (insert u s) ∪ (L u).biUnion F := by
        intro f hf
        by_cases h : f ∈ good L bad (insert u s)
        · exact mem_union_left _ h
        · rw [mem_good] at h
          push Not at h
          obtain ⟨x, hx, y, hy, conf⟩ := h
          have pick (w : U) (c : (w,(f w).val) ∈ bad u (f u).val) :
              f ∈ (L u).biUnion F :=
            mem_biUnion.mpr ⟨_, (f u).property, mem_biUnion.mpr
              ⟨_, c, mem_filter.mpr ⟨hf,rfl,rfl⟩⟩⟩
          apply mem_union_right
          rcases mem_insert.mp hx with rfl | hx
          · exact pick y conf
          rcases mem_insert.mp hy with rfl | hy
          · exact pick x (symm _ _ _ _ conf)
          exact ((mem_good L bad).mp hf x hx y hy conf).elim
      let b := ∑ a ∈ L u, ∑ p ∈ bad u a, (fixed L bad s u a p).card
      have hc : g s ≤ g (insert u s) + b := by
        refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
        exact (card_biUnion_le ..).trans (sum_le_sum (fun a _ => card_biUnion_le ..))
      have hb : b * ((L u).card * (4*t)) ≤ (L u).card * (t * (2*g s)) := by
        calc
          _ = ∑ a ∈ L u, ∑ p ∈ bad u a, (fixed L bad s u a p).card * ((L u).card * (4*t)) := by
            simp only [b, Finset.sum_mul]
          _ ≤ ∑ _a ∈ L u, t * (2*g s) := by
            apply sum_le_sum
            intro a ha
            calc
              _ ≤ ∑ _p ∈ bad u a, 2*g s := by
                apply sum_le_sum
                rintro ⟨v,b⟩ hp
                have herase : g (s.erase v) ≤ 2 * g s := by
                  by_cases hv : v ∈ s
                  · have hlt : (s.erase v).card < n := hs ▸ card_erase_lt_of_mem hv
                    simpa [insert_erase hv] using ih _ hlt (s.erase v) rfl v (notMem_erase v s)
                  · rw [erase_eq_of_notMem hv]
                    omega
                calc
                  _ = (fixed L bad s u a (v,b)).card * (L u).card * (4*t) := by ac_rfl
                  _ ≤ _ := Nat.mul_le_mul_left _ (hlist v)
                  _ ≤ _ := (count_fixed L bad s u a v b hu (other _ _ _ hp)).trans herase
              _ = (bad u a).card * (2*g s) := by simp
              _ ≤ _ := Nat.mul_le_mul_right _ (hdeg u a ha)
          _ = _ := by simp
      have positive : 0 < 2 * (L u).card * t := by
        have hLu := hlist u
        exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) ht
      have cancel : (2*b) * (2 * (L u).card * t) ≤ g s * (2 * (L u).card * t) := by
        calc
          _ = b * ((L u).card * (4*t)) := by simp only [show 4 = 2*2 by decide]; ac_rfl
          _ ≤ _ := hb
          _ = _ := by ac_rfl
      have hbl : 2*b ≤ g s := by
        by_contra hn
        exact (not_lt_of_ge cancel) (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) positive)
      omega
  have positive (s : Finset U) : 0 < g s := by
    induction s using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      have chooseColor (u : U) : (L u).Nonempty := card_pos.mp (by have := hlist u; omega)
      exact ⟨fun u => ⟨_, (chooseColor u).choose_spec⟩, (mem_good L bad).mpr (by simp)⟩
    | @insert u s hu ih =>
      have := step s.card s rfl u hu
      omega
  obtain ⟨f, hf⟩ := card_pos.mp (positive univ)
  exact ⟨fun u => (f u).val, fun u => (f u).property, fun u v =>
    (mem_good L bad).mp hf u (mem_univ _) v (mem_univ _)⟩
end MolloyReed.ConflictTransversal
end
section
namespace MolloyReed.SparseBatches
open MolloyReed.IndependentExtension
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Inhabited C]
omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Inhabited C] in
private theorem edgeColorAt_symm (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    {u v : V} (h : G.Adj u v) : edgeColorAt G e u v = edgeColorAt G e v u := by
  simp only [edgeColorAt, dif_pos h, dif_pos (G.adj_symm h)]
  exact congrArg some (congrArg e (Subtype.ext Sym2.eq_swap))
private theorem sparseChoice_of_transversal (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b) (r : ℕ)
    (select : ∀ (A : Finset V) (L : A → Finset C) (bad : A → C → Finset (A × C)),
      (∀ u, 4 * (2*r) ≤ (L u).card) →
      (∀ u a v b, (v,b) ∈ bad u a → (u,a) ∈ bad v b) →
      (∀ u a v b, (v,b) ∈ bad u a → v ≠ u) →
      (∀ u a, a ∈ L u → (bad u a).card ≤ 2*r) →
      ∃ f : A → C, (∀ u, f u ∈ L u) ∧ ∀ u v, (v,f v) ∉ bad u (f u)) :
    SparseChoice G e r := by
  classical
  intro A L lists sparse
  let hits (u : A) (a : C) (t : V) := G.Adj t u.val ∧ edgeColorAt G e t u.val = some a
  have uniqueTarget {u : A} {a : C} {t s : V} (ht : hits u a t) (hs : hits u a s) : t = s :=
    unique_neighbor_of_edge_color G e he u.val t s a (G.adj_symm ht.1) (G.adj_symm hs.1)
      ((edgeColorAt_symm G e ht.1).symm.trans ht.2) ((edgeColorAt_symm G e hs.1).symm.trans hs.2)
  let neighbors (t : V) := Finset.univ.filter (fun u : A => G.Adj t u.val)
  have neighborCap (t : V) : (neighbors t).card ≤ r := by
    apply le_trans _ (sparse t)
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  let same (u : A) (a : C) := Finset.univ.filter (fun y : A × C =>
    y.1 ≠ u ∧ G.Adj u.val y.1.val ∧ y.2 = a)
  let shared (u : A) (a : C) := Finset.univ.filter (fun y : A × C =>
    y.1 ≠ u ∧ ∃ t, hits u a t ∧ hits y.1 y.2 t)
  let bad (u : A) (a : C) := same u a ∪ shared u a
  have sameBound (u : A) (a : C) : (same u a).card ≤ r := by
    apply le_trans _ (neighborCap u.val)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.1⟩
    · intro p hp q hq h
      exact Prod.ext h ((Finset.mem_filter.mp hp).2.2.2.trans (Finset.mem_filter.mp hq).2.2.2.symm)
  have sharedBound (u : A) (a : C) : (shared u a).card ≤ r := by
    by_cases hcenter : ∃ t, hits u a t
    · obtain ⟨t, ht⟩ := hcenter
      have atTarget {p : A × C} (hp : p ∈ shared u a) : hits p.1 p.2 t := by
        obtain ⟨s, hs, hp'⟩ := (Finset.mem_filter.mp hp).2.2
        exact (uniqueTarget hs ht) ▸ hp'
      apply le_trans _ (neighborCap t)
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (atTarget hp).1⟩
      · intro p hp q hq hf
        apply Prod.ext hf
        have hcolor : edgeColorAt G e t p.1.val = edgeColorAt G e t q.1.val :=
          congrArg (fun x : A => edgeColorAt G e t x.val) hf
        exact Option.some.inj ((atTarget hp).2.symm.trans (hcolor.trans (atTarget hq).2))
    · have hnil : shared u a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨t, ht, _⟩ := (Finset.mem_filter.mp hp).2.2
        exact hcenter ⟨t, ht⟩
      simp [hnil]
  obtain ⟨f, member, consistent⟩ := select A (fun u => L u.val) bad
    (fun u => by have h := lists u.val u.property; omega)
    (by
      intro u a v b hb
      rcases Finset.mem_union.mp hb with hs | hs
      · obtain ⟨hne, ha, heq⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Ne.symm hne, G.adj_symm ha, heq.symm⟩))
      · obtain ⟨hne, t, hu, hv⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Ne.symm hne, t, hv, hu⟩)))
    (fun u a v b hb => (Finset.mem_union.mp hb).elim
      (fun h => (Finset.mem_filter.mp h).2.1) (fun h => (Finset.mem_filter.mp h).2.1))
    (fun u a _ => (Finset.card_union_le _ _).trans (by have h := sameBound u a
                                                       have h' := sharedBound u a
                                                       omega))
  let color (u : V) := if h : u ∈ A then f ⟨u,h⟩ else default
  have active (u : A) : color u.val = f u := by simp [color, u.property]
  refine ⟨color, fun u hu => (active ⟨u,hu⟩).symm ▸ member ⟨u,hu⟩, ?_, ?_⟩
  · intro u hu v hv hadj heq
    let x : A := ⟨u,hu⟩
    let y : A := ⟨v,hv⟩
    have hne : y ≠ x := fun h => (G.ne_of_adj hadj) (congrArg Subtype.val h).symm
    apply consistent x y
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hne, hadj, (active y).symm.trans (heq.symm.trans (active x))⟩))
  · intro t
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨huA,hut,heu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA,hvt,hev⟩ := Finset.mem_filter.mp hv
    by_contra hn
    let x : A := ⟨u,huA⟩
    let y : A := ⟨v,hvA⟩
    have different : y ≠ x := fun h => hn (congrArg Subtype.val h).symm
    apply consistent x y
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, different, t, ⟨hut, heu.symm.trans (congrArg some (active x))⟩,
        ⟨hvt, hev.symm.trans (congrArg some (active y))⟩⟩))
theorem eight_r_sparse_choice (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C)
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b) (r : ℕ) (hr : 0 < r) :
    SparseChoice G e r := by
  apply sparseChoice_of_transversal G e he r
  intro A L bad hlist symm other hdeg
  exact MolloyReed.ConflictTransversal.exists_selection L bad (by omega : 0 < 2*r) hlist hdeg
    (fun u a p h => other u a p.1 p.2 h) symm
theorem finish_fractional_reserve
    (q : ℕ) (hq : 0 < q)
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → C) (d : ℕ) (hd : 8*q ≤ d)
    (degreeBound : ∀ u, G.degree u ≤ d)
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ t, t ∈ (a : Sym2 V) ∧ t ∈ (b : Sym2 V)) → e a ≠ e b)
    (old : V → Option C) (proper : ProperPartial G old)
    (reserve : ∀ p : V → Option C, Extends p old → ∀ u, p u = none →
      d / q ≤ {a | ∀ w, G.Adj u w → p w ≠ some a}.ncard) :
    ∃ f : V → C, Extends (fun v => some (f v)) old ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ t, (incoming G e (fun v => some (f v)) t).card ≤
        (incoming G e old t).card + 2 ^ (8 * (8*q) + 8)) ∧
      ∀ t, {a : Sym2 V | t ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, f v = e ⟨a,ha⟩}.ncard ≤
        (incoming G e old t).card + 2 ^ (8 * (8*q) + 8) + 1 := by
  classical
  have h8 : 0 < 8*q := by omega
  have hr : 0 < d/(8*q) := Nat.div_pos hd h8
  have listSize : 8*(d/(8*q)) ≤ d/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      (8*(d/(8*q)))*q = (d/(8*q))*(8*q) := by ac_rfl
      _ ≤ d := Nat.div_mul_le_self d _
  obtain ⟨layer, cap⟩ := MolloyReed.LocalPartition.exists_neighborhood_partition
    h8 G d hd degreeBound
  have enough (p : V → Option C) (hp : Extends p old) (u : V) (hu : p u = none) :
      8*(d/(8*q)) ≤ (available G p u).card := by
    have hs : (available G p u : Set C) = {a | ∀ w, G.Adj u w → p w ≠ some a} := by
      ext a
      simp [available]
    rw [← Set.ncard_coe_finset, hs]
    exact listSize.trans (reserve p hp u hu)
  obtain ⟨f, hk, hproper, hin⟩ := finish_from_persistent_reserve G e _ _ layer old
    proper enough cap (eight_r_sparse_choice G e he _ hr)
  exact ⟨f, hk, hproper, hin, fun t => (rejects_le_incoming_succ G e he f t).trans
    (Nat.add_le_add_right (hin t) 1)⟩
end MolloyReed.SparseBatches
end
section
namespace OMA.MolloyReedCompletion
open SimpleGraph
private theorem duplicateStep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∃ H : SimpleGraph (V × Bool), ∃ _ : DecidableRel H.Adj,
      Nonempty (G ↪g H) ∧ ∀ (v : V) (b : Bool),
        H.degree (v,b) = G.degree v + if G.degree v < d then 1 else 0 := by
  let H : SimpleGraph (V × Bool) :=
    { Adj := fun x y =>
        (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
      symm := by
        constructor
        rintro x y (⟨h,h'⟩ | ⟨h,h',hz⟩)
        · exact Or.inl ⟨h.symm, h'.symm⟩
        · exact Or.inr ⟨h.symm, Ne.symm h', h ▸ hz⟩
      loopless := by
        constructor
        intro x
        simp }
  let hAdj : DecidableRel H.Adj := Classical.decRel _
  let e : G ↪g H :=
    { toEmbedding := ⟨fun v => (v, false), fun _ _ h => congrArg Prod.fst h⟩
      map_rel_iff' := by
        intro u v
        change (false = false ∧ G.Adj u v) ∨
          (u = v ∧ false ≠ false ∧ G.degree u < d) ↔ G.Adj u v
        simp }
  refine ⟨H, hAdj, ⟨e⟩, ?_⟩
  intro v b
  let same : V ↪ V × Bool :=
    ⟨fun w => (w,b), fun _ _ h => congrArg Prod.fst h⟩
  let old := (G.neighborFinset v).map same
  let cross : Finset (V × Bool) := if G.degree v < d then {(v,!b)} else ∅
  have hOld (w : V) (c : Bool) : (w,c) ∈ old ↔ b = c ∧ G.Adj v w := by
    change (w,c) ∈ (G.neighborFinset v).map same ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,h⟩
      change (z,b) = (w,c) at h
      obtain ⟨hw,hc⟩ := Prod.mk.inj h
      exact ⟨hc,(G.mem_neighborFinset v w).mp (hw ▸ hz)⟩
    · rintro ⟨hc, hw⟩
      refine ⟨w,(G.mem_neighborFinset v w).mpr hw,?_⟩
      change (w,b) = (w,c)
      rw [hc]
  have hNeighbors : H.neighborFinset (v,b) = old ∪ cross := by
    ext z
    rcases z with ⟨w,c⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, hOld]
    have hb : b ≠ c ↔ c = !b := by cases b <;> cases c <;> decide
    by_cases hd : G.degree v < d
    · simp [H, cross, hd, hb, eq_comm]
    · simp [H, cross, hd]
  have hdisjoint : Disjoint old cross := by
    by_cases hd : G.degree v < d
    · have hn : (v,!b) ∉ old := by rw [hOld]; simp
      simpa [cross, hd] using (Finset.disjoint_singleton_right.mpr hn)
    · simp [cross, hd]
  rw [← H.card_neighborFinset_eq_degree (v,b), hNeighbors,
    Finset.card_union_of_disjoint hdisjoint]
  by_cases hd : G.degree v < d <;> simp [old, cross, hd]
private theorem completionByDeficit (d t : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → (∀ v, d ≤ G.degree v + t) →
      ∃ W : Type, ∃ _ : Fintype W, ∃ _ : DecidableEq W, ∃ K : SimpleGraph W,
        ∃ _ : DecidableRel K.Adj, Nonempty (G ↪g K) ∧ K.IsRegularOfDegree d := by
  classical
  induction t with
  | zero =>
    intro V hV heq G hdec hlo hhi
    refine ⟨V, hV, heq, G, hdec, ⟨SimpleGraph.Embedding.refl⟩, ?_⟩
    intro v
    exact (hlo v).antisymm (by simpa using hhi v)
  | succ t ih =>
    intro V _ _ G _ hlo hhi
    obtain ⟨H,hHdec,⟨e⟩,hdegree⟩ := duplicateStep G d
    let _ : DecidableRel H.Adj := hHdec
    have hb (x : V × Bool) : H.degree x ≤ d ∧ d ≤ H.degree x + t := by
      rcases x with ⟨v,b⟩
      rw [hdegree]
      by_cases h : G.degree v < d
      · simp only [if_pos h]
        have h' := hhi v
        omega
      · simp only [if_neg h, add_zero]
        have h' := hlo v
        omega
    obtain ⟨W,hW,hWeq,K,hK,⟨f⟩,hKreg⟩ := ih H (fun v => (hb v).1) (fun v => (hb v).2)
    exact ⟨W,hW,hWeq,K,hK,⟨f.comp e⟩,hKreg⟩
private theorem regular_completion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ W : Type, ∃ _ : Fintype W, ∃ _ : DecidableEq W, ∃ K : SimpleGraph W,
      ∃ _ : DecidableRel K.Adj, Nonempty (G ↪g K) ∧ K.IsRegularOfDegree G.maxDegree :=
  completionByDeficit G.maxDegree G.maxDegree G G.degree_le_maxDegree
    (fun _ => Nat.le_add_left _ _)
end OMA.MolloyReedCompletion
namespace MolloyReedTransfer
open SimpleGraph
theorem pullback_isTotalColoring {V W ι : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (f : G ↪g K) {c : W ⊕ K.edgeSet → ι} (hc : K.IsTotalColoring c) :
    G.IsTotalColoring (fun x => c (x.map f f.mapEdgeSet)) := by
  have transfer_mem {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)) :
      f v ∈ (f.mapEdgeSet e : Sym2 W) :=
    Sym2.mem_map.mpr ⟨v, h, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact hc.1 (f u) (f v) (f.map_adj_iff.mpr huv)
  · intro e e' hne ⟨v, hv, hv'⟩
    exact hc.2.1 (f.mapEdgeSet e) (f.mapEdgeSet e')
      (f.mapEdgeSet.injective.ne hne) ⟨f v, transfer_mem hv, transfer_mem hv'⟩
  · intro v e hve
    exact hc.2.2 (f v) (f.mapEdgeSet e) (transfer_mem hve)
theorem maxDegree_le_of_regular {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {d : ℕ} (hK : K.IsRegularOfDegree d) : K.maxDegree ≤ d :=
  K.maxDegree_le_of_forall_degree_le d (fun v => (hK.degree_eq v).le)
end MolloyReedTransfer
namespace MolloyReedTransfer
open Finset SimpleGraph
theorem exists_vertex_coloring_of_maxDegree_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree < k) :
    ∃ c : V → Fin k, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  have hkpos : 0 < k := (Nat.zero_le G.maxDegree).trans_lt hk
  have color_on (S : Finset V) :
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => ⟨0,hkpos⟩, by simp⟩
    | @insert a S _ ih =>
        obtain ⟨c,hc⟩ := ih
        let bad : Finset (Fin k) := (S.filter (G.Adj a)).image c
        have hfilter : S.filter (G.Adj a) ⊆ G.neighborFinset a := by
          intro v hv
          exact (G.mem_neighborFinset a v).mpr (mem_filter.mp hv).2
        have hbad : bad.card < (univ : Finset (Fin k)).card := by
          rw [card_univ, Fintype.card_fin]
          calc
            bad.card ≤ (S.filter (G.Adj a)).card := card_image_le
            _ ≤ (G.neighborFinset a).card := card_le_card hfilter
            _ ≤ G.maxDegree := by rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree a
            _ < k := hk
        obtain ⟨color,_,hcolor⟩ := exists_mem_notMem_of_card_lt_card hbad
        have hfresh (v : V) (hv : v ∈ S) (hav : G.Adj a v) : color ≠ c v := by
          intro he
          exact hcolor (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hav⟩,he.symm⟩)
        let c' : V → Fin k := fun v => if v = a then color else c v
        refine ⟨c',?_⟩
        intro u hu v hv huv
        by_cases hea : u = a
        · subst u
          have hne : v ≠ a := (G.ne_of_adj huv).symm
          have hvS := (mem_insert.mp hv).resolve_left hne
          simpa [c',hne] using hfresh v hvS huv
        · have huS := (mem_insert.mp hu).resolve_left hea
          by_cases hve : v = a
          · subst v
            simpa [c',hea] using (hfresh u huS huv.symm).symm
          · have hvS := (mem_insert.mp hv).resolve_left hve
            simpa [c',hea,hve] using hc u huS v hvS huv
  obtain ⟨c,hc⟩ := color_on univ
  exact ⟨c,fun u v huv => hc u (mem_univ u) v (mem_univ v) huv⟩
end MolloyReedTransfer
namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
open SimpleGraph
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ e : G.edgeSet → Fin (G.maxDegree + 1),
      ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
        e a ≠ e b
def H2 : Prop :=
  ∃ D B : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), D ≤ d → G.IsRegularOfDegree d → ∀ e : G.edgeSet → Fin (d + 1),
    (∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b) →
    ∃ c : V → Fin (d + 1), (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, c v = e ⟨a, ha⟩}.ncard ≤ B
theorem finishColoring (hVizing : H1) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d B : ℕ}
    (e : G.edgeSet → Fin (d + 1))
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b)
    (c : V → Fin (d + 1)) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hB : ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a,
      c v = e ⟨a, ha⟩}.ncard ≤ B) :
    G.TotalColorable (d + 1 + (B + 1)) := by
  classical
  let bad : Set (Sym2 V) := {a | ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, c v = e ⟨a, ha⟩}
  let R := SimpleGraph.fromEdgeSet bad
  let : DecidableRel R.Adj := Classical.decRel _
  have hR : R.edgeSet = bad := by
    refine (SimpleGraph.edgeSet_eq_iff R bad).2 ⟨rfl, ?_⟩
    refine Set.disjoint_left.mpr ?_
    intro a ha hdiag
    exact G.not_isDiag_of_mem_edgeSet ha.choose (Sym2.mem_diagSet.mp hdiag)
  have hRB : R.maxDegree ≤ B := R.maxDegree_le_of_forall_degree_le B fun u => by
    have hset : R.incidenceSet u = {a | u ∈ a ∧ a ∈ bad} := by
      ext a
      simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, hR, and_comm]
    rw [← R.card_incidenceSet_eq_degree u, Set.fintypeCard_eq_ncard, hset]
    exact hB u
  obtain ⟨r, hr⟩ := hVizing R
  let oldImbed : Fin (d + 1) → Fin (d + 1 + (B + 1)) := Fin.castAdd (B + 1)
  let newImbed : Fin (R.maxDegree + 1) → Fin (d + 1 + (B + 1)) :=
    fun k => Fin.natAdd (d + 1) (Fin.castLE (Nat.succ_le_succ hRB) k)
  have oldInj : Function.Injective oldImbed := by
    intro x y h
    have hv := congrArg Fin.val h
    exact Fin.eq_of_val_eq hv
  have newInj : Function.Injective newImbed := by
    intro x y h
    apply Fin.eq_of_val_eq
    have hv := congrArg Fin.val h
    change d + 1 + x.val = d + 1 + y.val at hv
    omega
  have disjointPalettes (x : Fin (d + 1)) (y : Fin (R.maxDegree + 1)) :
      oldImbed x ≠ newImbed y := by
    intro h
    have hv := congrArg Fin.val h
    change x.val = d + 1 + y.val at hv
    exact (Nat.not_lt_of_ge (by omega)) x.isLt
  let paintEdge (a : G.edgeSet) : Fin (d + 1 + (B + 1)) :=
    if ha : (a : Sym2 V) ∈ R.edgeSet then newImbed (r ⟨a, ha⟩) else oldImbed (e a)
  refine ⟨Sum.elim (fun v => oldImbed (c v)) paintEdge, ?_, ?_, ?_⟩
  · intro u v huv eq
    exact hc u v huv (oldInj eq)
  · intro a b hab hmeet
    change paintEdge a ≠ paintEdge b
    by_cases ha : (a : Sym2 V) ∈ R.edgeSet <;> by_cases hb : (b : Sym2 V) ∈ R.edgeSet
    · intro eq
      simp only [paintEdge, dif_pos ha, dif_pos hb] at eq
      have hne : (⟨a.val, ha⟩ : R.edgeSet) ≠ ⟨b.val, hb⟩ :=
        fun h => by
          have hv := congrArg Subtype.val h
          exact hab (Subtype.ext hv)
      exact hr _ _ hne hmeet (newInj eq)
    · simp only [paintEdge, dif_pos ha, dif_neg hb]
      exact (disjointPalettes _ _).symm
    · simp only [paintEdge, dif_neg ha, dif_pos hb]
      exact disjointPalettes _ _
    · intro eq
      simp only [paintEdge, dif_neg ha, dif_neg hb] at eq
      exact he a b hab hmeet (oldInj eq)
  · intro v a hva
    change oldImbed (c v) ≠ paintEdge a
    by_cases ha : (a : Sym2 V) ∈ R.edgeSet
    · simp only [paintEdge, dif_pos ha]
      exact disjointPalettes _ _
    · intro eq
      simp only [paintEdge, dif_neg ha] at eq
      exact ha (hR.symm ▸ ⟨a.property, v, hva, oldInj eq⟩)
theorem main : H1 → H2 →
    type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed := by
  classical
  intro hVizing hReject
  obtain ⟨D, B, hReject⟩ := hReject
  refine ⟨max B D + 2, ?_⟩
  intro V _ _ G _
  let d := G.maxDegree
  obtain ⟨W, hW, hWeq, K, hKdec, ⟨f⟩, hKreg⟩ :=
    OMA.MolloyReedCompletion.regular_completion G
  let : Fintype W := hW
  let : DecidableEq W := hWeq
  let : DecidableRel K.Adj := hKdec
  have hKMax : K.maxDegree ≤ d := MolloyReedTransfer.maxDegree_le_of_regular hKreg
  obtain ⟨e', he'⟩ := hVizing K
  let e : K.edgeSet → Fin (d + 1) := fun a => Fin.castLE (Nat.succ_le_succ hKMax) (e' a)
  have he (a b : K.edgeSet) (hab : a ≠ b)
      (hmeet : ∃ v, v ∈ (a : Sym2 W) ∧ v ∈ (b : Sym2 W)) : e a ≠ e b := by
    intro h
    have hv := congrArg Fin.val h
    exact he' a b hab hmeet (Fin.eq_of_val_eq hv)
  have compatible :
      ∃ c : W → Fin (d + 1), (∀ u v, K.Adj u v → c u ≠ c v) ∧
        ∀ u, {a : Sym2 W | u ∈ a ∧ ∃ ha : a ∈ K.edgeSet, ∃ v ∈ a,
          c v = e ⟨a, ha⟩}.ncard ≤ max B D := by
    by_cases high : D ≤ d
    · obtain ⟨c, hproper, hbound⟩ := hReject K d high hKreg e he
      exact ⟨c, hproper, fun u => (hbound u).trans (le_max_left B D)⟩
    · obtain ⟨c, hproper⟩ :=
        MolloyReedTransfer.exists_vertex_coloring_of_maxDegree_lt K (Nat.lt_succ_of_le hKMax)
      refine ⟨c, hproper, fun u => ?_⟩
      have hsubset : {a : Sym2 W | u ∈ a ∧ ∃ ha : a ∈ K.edgeSet, ∃ v ∈ a,
          c v = e ⟨a, ha⟩} ⊆ K.incidenceSet u := by
        intro a ha
        exact ⟨ha.2.choose, ha.1⟩
      apply (Set.ncard_le_ncard hsubset).trans
      rw [← Set.fintypeCard_eq_ncard, K.card_incidenceSet_eq_degree, hKreg.degree_eq]
      exact (Nat.le_of_lt (Nat.lt_of_not_ge high)).trans (le_max_right B D)
  obtain ⟨c, hc, hlocal⟩ := compatible
  obtain ⟨paint, hpaint⟩ := finishColoring hVizing K e he c hc hlocal
  have hG : G.TotalColorable (d + 1 + (max B D + 1)) :=
    ⟨_, MolloyReedTransfer.pullback_isTotalColoring f hpaint⟩
  have upper : G.totalChromaticNumber ≤ d + 1 + (max B D + 1) :=
    Nat.sInf_le (show d + 1 + (max B D + 1) ∈ {k | G.TotalColorable k} from hG)
  omega
end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
end
section
section
section
open SimpleGraph Finset
namespace LeanPool.Vizing
variable {V : Type*} [DecidableEq V] {C : Type*}
structure PEC (G : SimpleGraph V) (C : Type*) where
  col : V → V → Option C
  col_symm : ∀ u v, col u v = col v u
  col_adj : ∀ {u v γ}, col u v = some γ → G.Adj u v
  col_proper : ∀ {u v w γ}, col u v = some γ → col u w = some γ → v = w
namespace PEC
variable {G : SimpleGraph V}
def IsFree (c : PEC G C) (v : V) (γ : C) : Prop := ∀ u, c.col v u ≠ some γ
def Extends (c c' : PEC G C) : Prop := ∀ u v, c.col u v ≠ none → c'.col u v ≠ none
omit [DecidableEq V] in
lemma Extends.trans {c₁ c₂ c₃ : PEC G C} (h₁ : Extends c₁ c₂) (h₂ : Extends c₂ c₃) :
    Extends c₁ c₃ := fun u v h => h₂ u v (h₁ u v h)
omit [DecidableEq V] in
lemma exists_free [Fintype V] [Fintype C] [DecidableRel G.Adj] (c : PEC G C)
    (hcard : G.maxDegree < Fintype.card C)
    (v : V) : ∃ γ, c.IsFree v γ := by
  by_contra hcon
  push Not at hcon
  simp only [IsFree, not_forall, not_not] at hcon
  choose g hg using hcon
  have hginj : Set.InjOn g (univ : Finset C) := by
    intro γ₁ _ γ₂ _ h
    have : (some γ₁ : Option C) = some γ₂ := by rw [← hg γ₁, ← hg γ₂, h]
    exact Option.some_injective _ this
  have hmem : ∀ γ ∈ (univ : Finset C), g γ ∈ G.neighborFinset v := by
    intro γ _
    exact (mem_neighborFinset _ _ _).2 (c.col_adj (hg γ))
  have hcards := Finset.card_le_card_of_injOn g hmem hginj
  simp only [card_univ, card_neighborFinset_eq_degree] at hcards
  exact absurd (hcards.trans (G.degree_le_maxDegree v)) (by omega)
def updFun (f : V → V → Option C) (x y : V) (o : Option C) : V → V → Option C :=
  fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then o else f u v
lemma updFun_of_ne {f : V → V → Option C} {x y u v : V} (o : Option C)
    (h : ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : updFun f x y o u v = f u v := if_neg h
@[simp] lemma updFun_left {f : V → V → Option C} {x y : V} (o : Option C) :
    updFun f x y o x y = o := if_pos (Or.inl ⟨rfl, rfl⟩)
def setEdge (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) : PEC G C where
  col := updFun c.col x y (some γ)
  col_symm := by
    intro u v
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
      exact c.col_symm u v
  col_adj := by
    intro u v δ h
    unfold updFun at h
    by_cases hc : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · rw [if_neg hc] at h
      exact c.col_adj h
  col_proper := by
    have key : ∀ u v δ, updFun c.col x y (some γ) u v = some δ →
        ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∨ c.col u v = some δ := by
      intro u v δ h
      unfold updFun at h
      by_cases hc : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      · exact Or.inl hc
      · rw [if_neg hc] at h
        exact Or.inr h
    have hcol : ∀ u v δ, updFun c.col x y (some γ) u v = some δ →
        (((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → δ = γ) := by
      intro u v δ h hc
      unfold updFun at h
      rw [if_pos hc] at h
      exact (Option.some_injective _ h).symm
    intro u v w δ h1 h2
    rcases key u v δ h1 with hc1 | hc1 <;> rcases key u w δ h2 with hc2 | hc2
    · rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        subst_vars <;> rfl
    · have hd1 := hcol u v δ h1 hc1
      subst hd1
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc2 (hx w)
      · exact absurd hc2 (hy w)
    · have hd2 := hcol u w δ h2 hc2
      subst hd2
      rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc1 (hx v)
      · exact absurd hc1 (hy v)
    · exact c.col_proper hc1 hc2
@[simp] lemma setEdge_col (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) :
    (c.setEdge γ hadj hx hy).col = updFun c.col x y (some γ) := rfl
lemma setEdge_col_of_ne_left (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) {w : V} (hwx : w ≠ x) (hwy : w ≠ y) (u : V) :
    (c.setEdge γ hadj hx hy).col w u = c.col w u :=
  updFun_of_ne _ (by tauto)
lemma isFree_setEdge_of_ne (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) {w : V} (hwx : w ≠ x) (hwy : w ≠ y) (δ : C) :
    (c.setEdge γ hadj hx hy).IsFree w δ ↔ c.IsFree w δ := by
  constructor <;> intro h u hu
  · exact h u (by rw [c.setEdge_col_of_ne_left γ hadj hx hy hwx hwy u]; exact hu)
  · rw [c.setEdge_col_of_ne_left γ hadj hx hy hwx hwy u] at hu
    exact h u hu
lemma extends_setEdge (c : PEC G C) {x y : V} (γ : C) (hadj : G.Adj x y)
    (hx : c.IsFree x γ) (hy : c.IsFree y γ) : Extends c (c.setEdge γ hadj hx hy) := by
  intro u v h
  simp only [setEdge_col, updFun]
  split
  · exact Option.some_ne_none _
  · exact h
end PEC
end LeanPool.Vizing
end
end
section
open SimpleGraph Finset
namespace LeanPool.Vizing
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
lemma degree_toSimpleGraph_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (Cp : H.ConnectedComponent)
    [∀ z : ↥Cp, Fintype (Cp.toSimpleGraph.neighborSet z)] (z : ↥Cp) :
    Cp.toSimpleGraph.degree z ≤ H.degree z.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, mem_neighborFinset] at ht ⊢
    exact ht
  · intro t _ s _ h
    exact Subtype.ext h
omit [DecidableEq V] in
theorem no_three_endpoints {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ z, H.degree z ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : H.degree u ≤ 1) (hv : H.degree v ≤ 1) (hw : H.degree w ≤ 1)
    (h1 : H.Reachable u v) (h2 : H.Reachable u w) : False := by
  classical
  set Cp := H.connectedComponentMk u with hCp
  have humem : u ∈ Cp := rfl
  have hvmem : v ∈ Cp := (ConnectedComponent.sound h1.symm : _)
  have hwmem : w ∈ Cp := (ConnectedComponent.sound h2.symm : _)
  set K := Cp.toSimpleGraph with hK
  have hKconn : K.Connected := Cp.connected_toSimpleGraph
  set u' : ↥Cp := ⟨u, humem⟩ with hu'
  set v' : ↥Cp := ⟨v, hvmem⟩ with hv'
  set w' : ↥Cp := ⟨w, hwmem⟩ with hw'
  have hdegK : ∀ z : ↥Cp, K.degree z ≤ H.degree z.1 := fun z => degree_toSimpleGraph_le Cp z
  set N := Fintype.card ↥Cp with hN
  set T : Finset ↥Cp := {u', v', w'} with hT
  have hTcard : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hu', hv', hw', Subtype.ext_iff, huv, huw]),
      Finset.card_insert_of_notMem (by simp [hv', hw', Subtype.ext_iff, hvw]),
      Finset.card_singleton]
  have hN3 : 3 ≤ N := by
    rw [hN, ← Finset.card_univ, ← hTcard]
    exact Finset.card_le_card (Finset.subset_univ T)
  have hsum : ∑ z : ↥Cp, K.degree z ≤ 2 * N - 3 := by
    have hsplit : ∑ z ∈ T, K.degree z + ∑ z ∈ (Finset.univ \ T), K.degree z
        = ∑ z : ↥Cp, K.degree z := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ T)
    have hT' : ∑ z ∈ T, K.degree z ≤ 3 := by
      calc ∑ z ∈ T, K.degree z ≤ ∑ _z ∈ T, 1 := by
            refine Finset.sum_le_sum ?_
            intro z hz
            rw [hT] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact le_trans (hdegK _) hu
            · exact le_trans (hdegK _) hv
            · exact le_trans (hdegK _) hw
        _ = 3 := by simp [hTcard]
    have hR : ∑ z ∈ (Finset.univ \ T), K.degree z ≤ 2 * (N - 3) := by
      calc ∑ z ∈ (Finset.univ \ T), K.degree z ≤ ∑ _z ∈ (Finset.univ \ T), 2 :=
            Finset.sum_le_sum fun z _ => le_trans (hdegK z) (hdeg z.1)
        _ = 2 * (N - 3) := by
            rw [Finset.sum_const, Finset.card_univ_sdiff, smul_eq_mul, hTcard, mul_comm, ← hN]
    omega
  have hhand : ∑ z : ↥Cp, K.degree z = 2 * #K.edgeFinset :=
    K.sum_degrees_eq_twice_card_edges
  have hedges : N ≤ #K.edgeFinset + 1 := by
    have hc := hKconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hN,
      ← Set.toFinset_card, ← edgeFinset] at hc
  omega
end LeanPool.Vizing
end
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} {C : Type*}
  {G : SimpleGraph V}
def kempeGraph (c : PEC G C) (a b : C) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b)
  symm.symm := by
    rintro u v ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rwa [c.col_symm v u]
  loopless := ⟨fun v h => h.1 rfl⟩
lemma kempeGraph_adj {c : PEC G C} {a b : C} {u v : V} :
    (c.kempeGraph a b).Adj u v ↔ u ≠ v ∧ (c.col u v = some a ∨ c.col u v = some b) := Iff.rfl
lemma kempeGraph_adj_of_col {c : PEC G C} {a b : C} {u v : V}
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Adj u v := by
  refine ⟨?_, h⟩
  rcases h with h | h <;> exact (c.col_adj h).ne
lemma reachable_of_col {c : PEC G C} {a b : C} {x u v : V}
    (hu : (c.kempeGraph a b).Reachable x u)
    (h : c.col u v = some a ∨ c.col u v = some b) : (c.kempeGraph a b).Reachable x v :=
  hu.trans (kempeGraph_adj_of_col h).reachable
section
variable [DecidableEq C]
open Classical in
noncomputable def kempeSwapFun (c : PEC G C) (a b : C) (x : V) : V → V → Option C :=
  fun u v => if (c.kempeGraph a b).Reachable x u ∧ (c.kempeGraph a b).Reachable x v
    then (c.col u v).map (Equiv.swap a b) else c.col u v
lemma kempeSwapFun_of_reachable (c : PEC G C) (a b : C) {x u : V}
    (hu : (c.kempeGraph a b).Reachable x u) (v : V) :
    c.kempeSwapFun a b x u v = (c.col u v).map (Equiv.swap a b) := by
  classical
  unfold kempeSwapFun
  by_cases hv : (c.kempeGraph a b).Reachable x v
  · rw [if_pos ⟨hu, hv⟩]
  · rw [if_neg (by tauto)]
    cases h : c.col u v with
    | none => simp
    | some γ =>
      have hγa : γ ≠ a := by
        rintro rfl
        exact hv (reachable_of_col hu (Or.inl h))
      have hγb : γ ≠ b := by
        rintro rfl
        exact hv (reachable_of_col hu (Or.inr h))
      simp [Equiv.swap_apply_of_ne_of_ne hγa hγb]
lemma kempeSwapFun_of_not_reachable (c : PEC G C) (a b : C) {x u : V}
    (hu : ¬ (c.kempeGraph a b).Reachable x u) (v : V) :
    c.kempeSwapFun a b x u v = c.col u v := by
  classical
  unfold kempeSwapFun
  rw [if_neg (by tauto)]
lemma kempeSwapFun_isSome (c : PEC G C) (a b : C) (x u v : V) :
    (c.kempeSwapFun a b x u v = none) ↔ (c.col u v = none) := by
  classical
  by_cases hu : (c.kempeGraph a b).Reachable x u
  · rw [kempeSwapFun_of_reachable c a b hu v]
    cases c.col u v <;> simp
  · rw [kempeSwapFun_of_not_reachable c a b hu v]
noncomputable def kempeSwap (c : PEC G C) (a b : C) (x : V) : PEC G C where
  col := c.kempeSwapFun a b x
  col_symm := by
    classical
    intro u v
    unfold kempeSwapFun
    by_cases h : (c.kempeGraph a b).Reachable x u ∧ (c.kempeGraph a b).Reachable x v
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, c.col_symm u v]
    · rw [if_neg h, if_neg (fun hh => h ⟨hh.2, hh.1⟩), c.col_symm u v]
  col_adj := by
    intro u v γ h
    by_cases hu : (c.kempeGraph a b).Reachable x u
    · rw [kempeSwapFun_of_reachable c a b hu v] at h
      cases hc : c.col u v with
      | none => rw [hc] at h; simp at h
      | some δ => exact c.col_adj hc
    · rw [kempeSwapFun_of_not_reachable c a b hu v] at h
      exact c.col_adj h
  col_proper := by
    intro u v w γ h1 h2
    by_cases hu : (c.kempeGraph a b).Reachable x u
    · rw [kempeSwapFun_of_reachable c a b hu v] at h1
      rw [kempeSwapFun_of_reachable c a b hu w] at h2
      cases hcv : c.col u v with
      | none => rw [hcv] at h1; simp at h1
      | some δ =>
        cases hcw : c.col u w with
        | none => rw [hcw] at h2; simp at h2
        | some ε =>
          rw [hcv] at h1
          rw [hcw] at h2
          simp only [Option.map_some] at h1 h2
          have : δ = ε := (Equiv.swap a b).injective (by
            rw [Option.some_injective _ h1, Option.some_injective _ h2])
          exact c.col_proper hcv (this ▸ hcw)
    · rw [kempeSwapFun_of_not_reachable c a b hu v] at h1
      rw [kempeSwapFun_of_not_reachable c a b hu w] at h2
      exact c.col_proper h1 h2
@[simp] lemma kempeSwap_col (c : PEC G C) (a b : C) (x : V) :
    (c.kempeSwap a b x).col = c.kempeSwapFun a b x := rfl
lemma extends_kempeSwap (c : PEC G C) (a b : C) (x : V) : Extends c (c.kempeSwap a b x) := by
  intro u v h
  rw [kempeSwap_col, ne_eq, kempeSwapFun_isSome]
  exact h
lemma isFree_kempeSwap_of_reachable (c : PEC G C) (a b : C) {x v : V}
    (hv : (c.kempeGraph a b).Reachable x v) (γ : C) :
    (c.kempeSwap a b x).IsFree v γ ↔ c.IsFree v (Equiv.swap a b γ) := by
  constructor
  · intro h u hu
    refine h u ?_
    rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hv u, hu]
    simp
  · intro h u hu
    rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hv u] at hu
    cases hc : c.col v u with
    | none => rw [hc] at hu; simp at hu
    | some δ =>
      rw [hc] at hu
      simp only [Option.map_some, Option.some.injEq] at hu
      refine h u ?_
      rw [hc, ← hu]
      simp
lemma isFree_kempeSwap_of_not_reachable (c : PEC G C) (a b : C) {x v : V}
    (hv : ¬ (c.kempeGraph a b).Reachable x v) (γ : C) :
    (c.kempeSwap a b x).IsFree v γ ↔ c.IsFree v γ := by
  constructor
  · intro h u hu
    exact h u (by rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u]; exact hu)
  · intro h u hu
    rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hv u] at hu
    exact h u hu
end
variable [Fintype V]
lemma kempe_degree_le_two (c : PEC G C) (a b : C) [DecidableRel (c.kempeGraph a b).Adj] (v : V) :
    (c.kempeGraph a b).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (c.kempeGraph a b).neighborFinset v ⊆
      ((c.kempeGraph a b).neighborFinset v).filter (fun u => c.col v u = some a) ∪
      ((c.kempeGraph a b).neighborFinset v).filter (fun u => c.col v u = some b) := by
    intro u hu
    have hu' := hu
    rw [mem_neighborFinset, kempeGraph_adj] at hu'
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hu'.2 with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hcarda : (((c.kempeGraph a b).neighborFinset v).filter
      (fun u => c.col v u = some a)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_filter] at hp hq
    exact c.col_proper hp.2 hq.2
  have hcardb : (((c.kempeGraph a b).neighborFinset v).filter
      (fun u => c.col v u = some b)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_filter] at hp hq
    exact c.col_proper hp.2 hq.2
  calc ((c.kempeGraph a b).neighborFinset v).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega
lemma kempe_degree_le_one_of_isFree (c : PEC G C) {a b : C} [DecidableRel (c.kempeGraph a b).Adj]
    {v : V} {γ : C} (hγ : γ = a ∨ γ = b) (hfree : c.IsFree v γ) :
    (c.kempeGraph a b).degree v ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro p hp q hq
  rw [mem_neighborFinset, kempeGraph_adj] at hp hq
  rcases hγ with rfl | rfl
  · rcases hp.2 with h | h
    · exact absurd h (hfree p)
    · rcases hq.2 with h' | h'
      · exact absurd h' (hfree q)
      · exact c.col_proper h h'
  · rcases hp.2 with h | h
    · rcases hq.2 with h' | h'
      · exact c.col_proper h h'
      · exact absurd h' (hfree q)
    · exact absurd h (hfree p)
end PEC
end LeanPool.Vizing
end
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]
  {G : SimpleGraph V}
structure IsFan (c : PEC G C) (x y : V) (n : ℕ) (f : ℕ → V) : Prop where
  start : f 0 = y
  uncoloured : c.col x y = none
  adj : ∀ i ≤ n, G.Adj x (f i)
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  step : ∀ i < n, ∃ γ, c.col x (f (i + 1)) = some γ ∧ c.IsFree (f i) γ
omit [DecidableEq V] [DecidableEq C] in
lemma IsFan.length_le {c : PEC G C} {x y : V} {n : ℕ} {f : ℕ → V} (h : c.IsFan x y n f) :
    n ≤ Fintype.card V := by
  classical
  have hcard : (Finset.range (n + 1)).card ≤ (Finset.univ : Finset V).card := by
    refine Finset.card_le_card_of_injOn f (fun i _ => Finset.mem_univ _) ?_
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact h.inj i (by omega) j (by omega) hij
  simp only [Finset.card_range, Finset.card_univ] at hcard
  omega
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma fan_rotate (x y : V) (f : ℕ → V) : ∀ (n : ℕ) (c : PEC G C) (b : C), c.IsFan x y n f →
    c.IsFree x b → c.IsFree (f n) b → ∃ c' : PEC G C, Extends c c' ∧ c'.col x y ≠ none := by
  classical
  intro n
  induction n with
  | zero =>
    intro c b hf hbx hbn
    have hy : y = f 0 := hf.start.symm
    subst hy
    refine ⟨c.setEdge b (hf.adj 0 le_rfl) hbx hbn, c.extends_setEdge b (hf.adj 0 le_rfl) hbx hbn,
      ?_⟩
    rw [setEdge_col, updFun_left]
    exact Option.some_ne_none _
  | succ n ih =>
    intro c b hf hbx hbn
    obtain ⟨γ, hγ, hγfree⟩ := hf.step n (Nat.lt_succ_self n)
    have hadj : G.Adj x (f (n + 1)) := hf.adj (n + 1) le_rfl
    have hnex : ∀ i, i ≤ n + 1 → f i ≠ x := fun i hi => (hf.adj i hi).ne'
    have hnelast : ∀ i, i ≤ n → f i ≠ f (n + 1) := by
      intro i hi hcon
      have := hf.inj i (by omega) (n + 1) le_rfl hcon
      omega
    set c1 := c.setEdge b hadj hbx hbn with hc1
    have hcolne : ∀ w u, w ≠ x → w ≠ f (n + 1) → c1.col w u = c.col w u := fun w u hw hw' =>
      c.setEdge_col_of_ne_left b hadj hbx hbn hw hw' u
    have hcolx : ∀ u, u ≠ f (n + 1) → c1.col x u = c.col x u := by
      intro u hu
      rw [hc1, setEdge_col]
      exact updFun_of_ne _ (by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hu h
        · exact hadj.ne h)
    have hbγ : b ≠ γ := by
      rintro rfl
      exact hbx _ hγ
    have hfan1 : c1.IsFan x y n f := by
      refine ⟨hf.start, ?_, fun i hi => hf.adj i (by omega),
        fun i hi j hj hij => hf.inj i (by omega) j (by omega) hij, ?_⟩
      · rw [← hf.start, hcolx (f 0) (hnelast 0 (by omega))]
        rw [hf.start]
        exact hf.uncoloured
      · intro i hi
        obtain ⟨δ, hδ, hδfree⟩ := hf.step i (by omega)
        refine ⟨δ, ?_, ?_⟩
        · rw [hcolx (f (i + 1)) (hnelast (i + 1) (by omega))]
          exact hδ
        · rw [hc1, c.isFree_setEdge_of_ne b hadj hbx hbn (hnex i (by omega))
            (hnelast i (by omega)) δ]
          exact hδfree
    have hγx : c1.IsFree x γ := by
      intro u hu
      by_cases hcase : u = f (n + 1)
      · subst hcase
        rw [hc1, setEdge_col, updFun_left] at hu
        exact hbγ (Option.some_injective _ hu)
      · rw [hcolx u hcase] at hu
        exact hcase (c.col_proper hu hγ)
    have hγn : c1.IsFree (f n) γ := by
      rw [hc1, c.isFree_setEdge_of_ne b hadj hbx hbn (hnex n (by omega))
        (hnelast n le_rfl) γ]
      exact hγfree
    obtain ⟨c', hext, hcol'⟩ := ih c1 γ hfan1 hγx hγn
    exact ⟨c', (c.extends_setEdge b hadj hbx hbn).trans hext, hcol'⟩
omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma exists_maximal_fan [Finite V] (c : PEC G C) {x y : V}
    (hadj : G.Adj x y) (hnone : c.col x y = none) :
    ∃ (n : ℕ) (f : ℕ → V), c.IsFan x y n f ∧
      ∀ (m : ℕ) (g : ℕ → V), c.IsFan x y m g → m ≤ n := by
  classical
  let : Fintype V := Fintype.ofFinite V
  set P : ℕ → Prop := fun n => ∃ g : ℕ → V, c.IsFan x y n g with hP
  have hP0 : P 0 := by
    refine ⟨fun _ => y, rfl, hnone, fun i _ => hadj, ?_, ?_⟩
    · intro i hi j hj _
      omega
    · intro i hi
      omega
  set N := Fintype.card V with hN
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨Nat.findGreatest P N, hspec.choose, hspec.choose_spec, ?_⟩
  intro m g hg
  by_contra hcon
  push Not at hcon
  exact Nat.findGreatest_is_greatest hcon hg.length_le ⟨g, hg⟩
end PEC
end LeanPool.Vizing
end
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} {C : Type*}
  {G : SimpleGraph V}
section
variable [DecidableEq C]
lemma isFan_kempeSwap (c : PEC G C) {x y : V} {n : ℕ} {f : ℕ → V} (hfan : c.IsFan x y n f)
    {a b : C} (ha : c.IsFree x a) (w : V) {m : ℕ} (hm : m ≤ n)
    (hbreak : ∀ i < m, c.col x (f (i + 1)) = some b →
      ((c.kempeGraph a b).Reachable w (f i) ↔ (c.kempeGraph a b).Reachable w x)) :
    (c.kempeSwap a b w).IsFan x y m f := by
  classical
  refine ⟨hfan.start, ?_, fun i hi => hfan.adj i (hi.trans hm),
    fun i hi j hj hij => hfan.inj i (hi.trans hm) j (hj.trans hm) hij, ?_⟩
  · by_cases hxw : (c.kempeGraph a b).Reachable w x
    · rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hxw y, hfan.uncoloured]
      rfl
    · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hxw y]
      exact hfan.uncoloured
  · intro i hi
    obtain ⟨γ, hγ, hγfree⟩ := hfan.step i (hi.trans_le hm)
    have hγa : γ ≠ a := by
      rintro rfl
      exact ha _ hγ
    by_cases hxw : (c.kempeGraph a b).Reachable w x
    · refine ⟨Equiv.swap a b γ, ?_, ?_⟩
      · rw [kempeSwap_col, kempeSwapFun_of_reachable c a b hxw (f (i + 1)), hγ]
        rfl
      · by_cases hiw : (c.kempeGraph a b).Reachable w (f i)
        · rw [isFree_kempeSwap_of_reachable c a b hiw]
          simpa using hγfree
        · have hγb : γ ≠ b := by
            rintro rfl
            exact hiw ((hbreak i hi hγ).2 hxw)
          rw [isFree_kempeSwap_of_not_reachable c a b hiw,
            Equiv.swap_apply_of_ne_of_ne hγa hγb]
          exact hγfree
    · refine ⟨γ, ?_, ?_⟩
      · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c a b hxw (f (i + 1))]
        exact hγ
      · by_cases hiw : (c.kempeGraph a b).Reachable w (f i)
        · have hγb : γ ≠ b := by
            rintro rfl
            exact hxw ((hbreak i hi hγ).1 hiw)
          rw [isFree_kempeSwap_of_reachable c a b hiw,
            Equiv.swap_apply_of_ne_of_ne hγa hγb]
          exact hγfree
        · rw [isFree_kempeSwap_of_not_reachable c a b hiw]
          exact hγfree
end
variable [Fintype V] [Fintype C]
theorem vizing_step [DecidableRel G.Adj] (c : PEC G C) (hcard : G.maxDegree < Fintype.card C)
    {x y : V} (hadj : G.Adj x y) (hnone : c.col x y = none) :
    ∃ c' : PEC G C, Extends c c' ∧ c'.col x y ≠ none := by
  classical
  obtain ⟨n, f, hfan, hmax⟩ := c.exists_maximal_fan hadj hnone
  obtain ⟨a, ha⟩ := c.exists_free hcard x
  obtain ⟨b, hb⟩ := c.exists_free hcard (f n)
  by_cases han : c.IsFree (f n) a
  · exact fan_rotate x y f n c a hfan ha han
  by_cases hbx : c.IsFree x b
  · exact fan_rotate x y f n c b hfan hbx hb
  obtain ⟨z, hz⟩ : ∃ z, c.col x z = some b := by
    by_contra hcon
    push Not at hcon
    exact hbx hcon
  have hzadj : G.Adj x z := c.col_adj hz
  have hzfan : ∃ i ≤ n, f i = z := by
    by_contra hcon
    push Not at hcon
    set g : ℕ → V := fun i => if i = n + 1 then z else f i with hg
    have hgi : ∀ i, i ≤ n → g i = f i := fun i hi => if_neg (by omega)
    have hgn1 : g (n + 1) = z := if_pos rfl
    have hgfan : c.IsFan x y (n + 1) g := by
      refine ⟨by rw [hgi 0 (by omega)]; exact hfan.start, hfan.uncoloured, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · rw [hgi i (by omega)]
          exact hfan.adj i (by omega)
        · have hin : i = n + 1 := by omega
          subst hin
          rw [hgn1]
          exact hzadj
      · intro i hi j hj hij
        rcases Nat.lt_or_ge i (n + 1) with h | h <;> rcases Nat.lt_or_ge j (n + 1) with h' | h'
        · rw [hgi i (by omega), hgi j (by omega)] at hij
          exact hfan.inj i (by omega) j (by omega) hij
        · exfalso
          have hjn : j = n + 1 := by omega
          subst hjn
          rw [hgi i (by omega), hgn1] at hij
          exact hcon i (by omega) hij
        · exfalso
          have hin : i = n + 1 := by omega
          subst hin
          rw [hgi j (by omega), hgn1] at hij
          exact hcon j (by omega) hij.symm
        · omega
      · intro i hi
        rcases Nat.lt_or_ge i n with h | h
        · obtain ⟨γ, hγ, hγfree⟩ := hfan.step i h
          exact ⟨γ, by rw [hgi (i + 1) (by omega)]; exact hγ,
            by rw [hgi i (by omega)]; exact hγfree⟩
        · have hin : i = n := by omega
          subst hin
          exact ⟨b, by rw [hgn1]; exact hz, by rw [hgi _ le_rfl]; exact hb⟩
    have := hmax (n + 1) g hgfan
    omega
  obtain ⟨i, hin, hiz⟩ := hzfan
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [hfan.start] at hiz
    rw [hiz] at hnone
    rw [hnone] at hz
    simp at hz
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hbxcol : c.col x (f (j + 1)) = some b := by rw [hiz]; exact hz
  have hbj : c.IsFree (f j) b := by
    obtain ⟨γ, hγ, hγfree⟩ := hfan.step j (by omega)
    have hγb : γ = b := Option.some_injective _ (by rw [← hγ, hbxcol])
    rw [← hγb]
    exact hγfree
  have hxfn : x ≠ f n := (hfan.adj n le_rfl).ne
  have hxfj : x ≠ f j := (hfan.adj j (by omega)).ne
  have hfnfj : f n ≠ f j := by
    intro h
    have := hfan.inj n le_rfl j (by omega) h
    omega
  have hdeg2 : ∀ v, (c.kempeGraph a b).degree v ≤ 2 := c.kempe_degree_le_two a b
  have hdegx : (c.kempeGraph a b).degree x ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inl rfl) ha
  have hdegn : (c.kempeGraph a b).degree (f n) ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inr rfl) hb
  have hdegj : (c.kempeGraph a b).degree (f j) ≤ 1 :=
    c.kempe_degree_le_one_of_isFree (Or.inr rfl) hbj
  by_cases hRn : (c.kempeGraph a b).Reachable x (f n)
  ·
    have hRj : ¬ (c.kempeGraph a b).Reachable x (f j) := fun hRj =>
      no_three_endpoints hdeg2 hxfn hxfj hfnfj hdegx hdegn hdegj hRn hRj
    have hxnotR : ¬ (c.kempeGraph a b).Reachable (f j) x := fun h => hRj h.symm
    have hfan2 : (c.kempeSwap a b (f j)).IsFan x y j f := by
      refine c.isFan_kempeSwap hfan ha (f j) (by omega) ?_
      intro i' hi' hcol
      exfalso
      have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
      have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
      omega
    have hax : (c.kempeSwap a b (f j)).IsFree x a :=
      (isFree_kempeSwap_of_not_reachable c a b hxnotR a).2 ha
    have hajfree : (c.kempeSwap a b (f j)).IsFree (f j) a :=
      (isFree_kempeSwap_of_reachable c a b (Reachable.refl _) a).2 (by simpa using hbj)
    obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f j _ a hfan2 hax hajfree
    exact ⟨c', (c.extends_kempeSwap a b (f j)).trans hext, hcol'⟩
  ·
    have hxR : (c.kempeGraph a b).Reachable x x := Reachable.refl x
    have hbx1 : (c.kempeSwap a b x).IsFree x b :=
      (isFree_kempeSwap_of_reachable c a b hxR b).2 (by simpa using ha)
    by_cases hRj : (c.kempeGraph a b).Reachable x (f j)
    · have hfan2 : (c.kempeSwap a b x).IsFan x y n f := by
        refine c.isFan_kempeSwap hfan ha x le_rfl ?_
        intro i' hi' hcol
        have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
        have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
        have h3 : i' = j := by omega
        subst h3
        exact ⟨fun _ => hxR, fun _ => hRj⟩
      have hbn1 : (c.kempeSwap a b x).IsFree (f n) b :=
        (isFree_kempeSwap_of_not_reachable c a b hRn b).2 hb
      obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f n _ b hfan2 hbx1 hbn1
      exact ⟨c', (c.extends_kempeSwap a b x).trans hext, hcol'⟩
    · have hfan2 : (c.kempeSwap a b x).IsFan x y j f := by
        refine c.isFan_kempeSwap hfan ha x (by omega) ?_
        intro i' hi' hcol
        exfalso
        have h1 : f (i' + 1) = f (j + 1) := c.col_proper hcol hbxcol
        have h2 := hfan.inj (i' + 1) (by omega) (j + 1) (by omega) h1
        omega
      have hbj1 : (c.kempeSwap a b x).IsFree (f j) b :=
        (isFree_kempeSwap_of_not_reachable c a b hRj b).2 hbj
      obtain ⟨c', hext, hcol'⟩ := fan_rotate x y f j _ b hfan2 hbx1 hbj1
      exact ⟨c', (c.extends_kempeSwap a b x).trans hext, hcol'⟩
end PEC
end LeanPool.Vizing
end
section
open SimpleGraph Finset
namespace LeanPool.Vizing
namespace PEC
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [Fintype C] [DecidableEq C]
  {G : SimpleGraph V}
def empty (G : SimpleGraph V) (C : Type*) : PEC G C where
  col := fun _ _ => none
  col_symm := fun _ _ => rfl
  col_adj := by intro u v γ h; exact absurd h (by simp)
  col_proper := by intro u v w γ h; exact absurd h (by simp)
noncomputable def uncoloured [DecidableRel G.Adj] (c : PEC G C) : Finset (V × V) :=
  {p ∈ (Finset.univ : Finset (V × V)) | G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none}
omit [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma mem_uncoloured [DecidableRel G.Adj] (c : PEC G C) (p : V × V) :
    p ∈ c.uncoloured ↔ G.Adj p.1 p.2 ∧ c.col p.1 p.2 = none := by
  classical
  simp [uncoloured]
omit [DecidableEq V] [DecidableEq C] in
theorem exists_total [DecidableRel G.Adj] (hcard : G.maxDegree < Fintype.card C) :
    ∃ c : PEC G C, ∀ u v, G.Adj u v → c.col u v ≠ none := by
  classical
  suffices H : ∀ (k : ℕ) (c : PEC G C), c.uncoloured.card ≤ k →
      ∃ c' : PEC G C, ∀ u v, G.Adj u v → c'.col u v ≠ none by
    exact H (empty G C).uncoloured.card (empty G C) le_rfl
  intro k
  induction k with
  | zero =>
    intro c hk
    refine ⟨c, fun u v huv hcol => ?_⟩
    have hmem : (u, v) ∈ c.uncoloured := (c.mem_uncoloured (u, v)).2 ⟨huv, hcol⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  | succ k ih =>
    intro c hk
    by_cases hall : ∀ u v, G.Adj u v → c.col u v ≠ none
    · exact ⟨c, hall⟩
    · push Not at hall
      obtain ⟨x, y, hadj, hnone⟩ := hall
      obtain ⟨c1, hext, hc1⟩ := vizing_step c hcard hadj (by simpa using hnone)
      refine ih c1 ?_
      have hsub : c1.uncoloured ⊆ c.uncoloured := by
        intro p hp
        rw [mem_uncoloured] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_contra hcon
        exact (hext p.1 p.2 hcon) hp.2
      have hxy : (x, y) ∈ c.uncoloured := (c.mem_uncoloured (x, y)).2 ⟨hadj, by simpa using hnone⟩
      have hxy' : (x, y) ∉ c1.uncoloured := by
        rw [mem_uncoloured]
        rintro ⟨-, h⟩
        exact hc1 h
      have hlt : c1.uncoloured.card < c.uncoloured.card :=
        Finset.card_lt_card ⟨hsub, fun hcon => hxy' (hcon hxy)⟩
      omega
def edgeOption (c : PEC G C) (e : Sym2 V) : Option C :=
  Sym2.lift ⟨c.col, c.col_symm⟩ e
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
@[simp] lemma edgeOption_mk (c : PEC G C) (u v : V) :
    c.edgeOption s(u, v) = c.col u v := rfl
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma edgeOption_ne_none (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 ≠ none := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact htot u v he
noncomputable def edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) : C :=
  Classical.choose (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))
omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma edgeOption_eq_some_edgeColor (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) (e : G.edgeSet) :
    c.edgeOption e.1 = some (c.edgeColor htot e) :=
  Classical.choose_spec (Option.ne_none_iff_exists'.mp (c.edgeOption_ne_none htot e))
noncomputable def lineGraphColoring (c : PEC G C)
    (htot : ∀ u v, G.Adj u v → c.col u v ≠ none) : (G.lineGraph).Coloring C :=
  Coloring.mk (c.edgeColor htot) (by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj
    rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv₂
    intro hcol
    have hγ := c.edgeOption_eq_some_edgeColor htot ⟨s(v, u), he₁⟩
    have hδ := c.edgeOption_eq_some_edgeColor htot ⟨s(v, w), he₂⟩
    simp only [edgeOption_mk] at hγ hδ
    rw [← hcol] at hδ
    have huw : u = w := c.col_proper hγ hδ
    subst huw
    exact hne (Subtype.ext rfl))
end PEC
theorem lineGraph_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.lineGraph).Colorable (G.maxDegree + 1) := by
  classical
  obtain ⟨c, hc⟩ := PEC.exists_total (G := G) (C := Fin (G.maxDegree + 1))
    (by simp)
  exact ⟨c.lineGraphColoring hc⟩
end LeanPool.Vizing
end
theorem OMA.vizingBound : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H1 := by
  intro V _ _ G _
  obtain ⟨c⟩ := LeanPool.Vizing.lineGraph_colorable G
  exact ⟨c, fun a b hab hv => c.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hab, hv⟩)⟩
end
section
namespace MolloyReed.MixedExtensionFinish
open Finset SafePairRound PersistentReserve MixedExtensionWitness
open IndependentExtension SparseBatches
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def opportunity (core : V → Option (Fin k)) (v x : V) (a : Fin k) : Prop :=
  G.Adj v x ∧ core x = none ∧ a ∈ used (G.neighborFinset v) core ∧
    a ∉ used (G.neighborFinset x) core
noncomputable def target (δ : ℝ) (d : ℕ) := ⌊δ/(3*2^60)*((d+1:ℕ):ℝ)⌋₊
theorem mixed_repeats (core old : V → Option (Fin k)) (v : V) :
    keptColors (opportunity G core v) old ⊆
      PersistentReserve.repeated (G.neighborFinset v) (OverlaySeed.overlay G old core) := by
  intro a ha
  obtain ⟨x,⟨vx,blank,seen,fresh⟩,picked⟩ := (mem_filter.mp ha).2
  obtain ⟨y,vy,cy⟩ := mem_used.mp seen
  have cx := (OverlaySeed.colored_iff G old core x a).mpr (Or.inr
    ⟨blank,picked,fun z xz h => fresh (mem_used.mpr ⟨z,(G.mem_neighborFinset ..).mpr xz,h⟩)⟩)
  have cy' := (OverlaySeed.colored_iff G old core y a).mpr (Or.inl cy)
  have ne : x ≠ y := by rintro rfl; simp [blank] at cy
  have sub : ({x,y} : Finset V) ⊆ (G.neighborFinset v).filter (fun z =>
      OverlaySeed.overlay G old core z = some a) := insert_subset
    (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr vx,cx⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨vy,cy'⟩))
  exact mem_filter.mpr ⟨mem_used.mpr ⟨y,vy,cy'⟩,by simpa [ne] using card_le_card sub⟩
def guaranteed (core : V → Option (Fin k)) (v : V) :=
  k - ((used (G.neighborFinset v) core).card + (holes (G.neighborFinset v) core).card)
omit [DecidableEq V] in
theorem guaranteed_le (core p : V → Option (Fin k)) (v : V) (ext : PersistentReserve.Extends core p) :
    guaranteed G core v ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  have h := fresh_lower_bound (G.neighborFinset v) core p ext
  rw [Fintype.card_fin] at h
  have eq : {a | ∀ w, G.Adj v w → p w ≠ some a} = (↑(univ \ used (G.neighborFinset v) p) : Set (Fin k)) := by
    ext a
    simp [mem_used]
  rwa [eq,Set.ncard_coe_finset]
end MolloyReed.MixedExtensionFinish
end
section
namespace MolloyReed.BlankPairFinish
open Finset Filter SafePairRound PersistentReserve MixedExtensionFinish
open IndependentExtension SparseBatches
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def legal (core : V → Option (Fin k)) (x : V) (a : Fin k) : Prop :=
  core x = none ∧ a ∉ used (G.neighborFinset x) core
theorem blank_repeats (core old : V → Option (Fin k)) (v : V) :
    BlankPairWitness.keptColors G (legal G core) v old ⊆
      PersistentReserve.repeated (G.neighborFinset v) (OverlaySeed.overlay G old core) := by
  intro a ha
  obtain ⟨x,y,h,cx,cy⟩ := (mem_filter.mp ha).2
  obtain ⟨vx,vy,ne,_,lx,ly⟩ := h
  have color (w : V) (hw : legal G core w a) (cw : old w = some a) :
      OverlaySeed.overlay G old core w = some a := (OverlaySeed.colored_iff G old core w a).mpr
    (Or.inr ⟨hw.1,cw,fun z wz eq => hw.2 (mem_used.mpr ⟨z,(G.mem_neighborFinset ..).mpr wz,eq⟩)⟩)
  have both : ({x,y} : Finset V) ⊆ (G.neighborFinset v).filter (fun z =>
      OverlaySeed.overlay G old core z = some a) := insert_subset
    (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr vx,color x lx cx⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr vy,color y ly cy⟩))
  exact mem_filter.mpr ⟨mem_used.mpr ⟨x,(G.mem_neighborFinset ..).mpr vx,color x lx cx⟩,
    by simpa [ne] using card_le_card both⟩
omit [DecidableEq V] in
private theorem repeated_congr (v : V) (core a b : V → Option (Fin k))
    (same : ∀ x, G.Adj v x → a x = b x) :
    PersistentReserve.repeated (G.neighborFinset v) (OverlaySeed.overlay G a core) =
      PersistentReserve.repeated (G.neighborFinset v) (OverlaySeed.overlay G b core) := by
  classical
  let N := G.neighborFinset v
  have eq (x : V) (hx : x ∈ N) : OverlaySeed.overlay G a core x = OverlaySeed.overlay G b core x := by
    simp [OverlaySeed.overlay,same x ((G.mem_neighborFinset ..).mp hx)]
  have sets (c : Fin k) : N.filter (fun x => OverlaySeed.overlay G a core x = some c) =
      N.filter (fun x => OverlaySeed.overlay G b core x = some c) :=
    filter_congr (fun x hx => by rw [eq x hx])
  have im : N.image (OverlaySeed.overlay G a core) = N.image (OverlaySeed.overlay G b core) :=
    image_congr eq
  change PersistentReserve.repeated N _ = PersistentReserve.repeated N _
  ext c
  simp only [PersistentReserve.repeated,PersistentReserve.used,mem_filter,im,sets]
theorem three_route_seed {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → (∀ z, G.degree z ≤ d) → ∀ e : G.edgeSet → Fin (d+1),
      (∀ a b : G.edgeSet, a ≠ b → (∃ t, t ∈ (a:Sym2 V) ∧ t ∈ (b:Sym2 V)) → e a ≠ e b) →
      ∀ core : V → Option (Fin (d+1)), ProperPartial G core →
      ∃ c : V → Option (Fin (d+1)), PersistentReserve.Extends core c ∧ ProperPartial G c ∧
        (∀ t, (incoming G e c t).card ≤ (incoming G e core t).card + 1) ∧
        ∀ v, (δ*((d+1:ℕ):ℝ)^2 ≤ (MixedExtensionWitness.mass (opportunity G core v):ℝ) ∨
          δ*((d+1:ℕ):ℝ)^3 ≤ (BlankPairWitness.mass G (legal G core) v:ℝ)) →
          target δ d ≤ (PersistentReserve.repeated (G.neighborFinset v) c).card := by
  obtain ⟨K₁,h₁⟩ := eventually_atTop.1 (MixedExtensionSeed.eventually_actual_failure_count.{0} hδ)
  obtain ⟨K₂,h₂⟩ := eventually_atTop.1 (BlankPairTail.eventually_actual_failure_count.{0} hδ)
  refine ⟨max 1 (max K₁ K₂),?_⟩
  intro W _ _ H _ d hd deg e edge core pc
  classical
  let label := SimultaneousSeed.edgeLabel H e
  let rich (v : W) := δ*((d+1:ℕ):ℝ)^2 ≤ (MixedExtensionWitness.mass (opportunity H core v):ℝ) ∨
    δ*((d+1:ℕ):ℝ)^3 ≤ (BlankPairWitness.mass H (legal H core) v:ℝ)
  let bad (v : W) (old : W → Option (Fin (d+1))) := rich v ∧
    (PersistentReserve.repeated (H.neighborFinset v) (OverlaySeed.overlay H old core)).card < target δ d
  have localTest (v) (a b) (same : ∀ x, H.Adj v x → a x = b x) : bad v a ↔ bad v b := by
    simp [bad,repeated_congr H v core a b same]
  have size (z : W) : H.degree z ≤ d+1 := (deg z).trans (Nat.le_succ d)
  have quota : (target δ d : ℝ) ≤ δ/(3*2^60)*((d+1:ℕ):ℝ) := Nat.floor_le (by positivity)
  have tail (v : W) : Nat.card {f : W → Fin (d+1) // bad v (clean H label f)}*(d+1)^8 ≤
      Fintype.card (W → Fin (d+1)) := by
    let badAt (f : W → Fin (d+1)) := bad v (clean H label f)
    have transfer (P : (W → Fin (d+1)) → Prop) (sub : ∀ f, badAt f → P f)
        (small : Nat.card {f // P f}*(d+1)^8 ≤ Fintype.card (W → Fin (d+1))) :
        Nat.card {f // badAt f}*(d+1)^8 ≤ Fintype.card (W → Fin (d+1)) := by
      let F (f : {f // badAt f}) : {f // P f} := ⟨f.val,sub f.val f.property⟩
      have inj : Function.Injective F := fun _ _ h => Subtype.ext (congrArg (fun z : {f // P f} => z.val) h)
      exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective F inj)).trans small
    by_cases h : rich v
    · rcases h with m | b
      · apply transfer (fun f => (MixedExtensionWitness.keptColors (opportunity H core v) (clean H label f)).card < target δ d)
          (fun f fail => (card_le_card (mixed_repeats H core (clean H label f) v)).trans_lt fail.2)
        exact h₁ (d+1) (by omega) W H label size (SimultaneousSeed.edgeLabel_symm H e)
          (SimultaneousSeed.edgeLabel_proper H e edge) v _ (fun _ _ h => h.1) _ quota m
      · apply transfer (fun f => (BlankPairWitness.keptColors H (legal H core) v (clean H label f)).card < target δ d)
          (fun f fail => (card_le_card (blank_repeats H core (clean H label f) v)).trans_lt fail.2)
        exact h₂ (d+1) (by omega) W H label size (SimultaneousSeed.edgeLabel_symm H e)
          (SimultaneousSeed.edgeLabel_proper H e edge) v _ _ quota b
    · have : IsEmpty {f : W → Fin (d+1) // bad v (clean H label f)} := ⟨fun f => h f.property.1⟩
      simp
  obtain ⟨f,success⟩ := LocalAvoidance.simultaneous_of_tail H label bad localTest d (by omega) deg tail
  let old := clean H label f
  refine ⟨OverlaySeed.overlay H old core,fun x a h => (OverlaySeed.colored_iff H old core x a).mpr
    (Or.inl h),OverlaySeed.proper H old core (fun _ _ _ adj hx hy =>
      clean_proper H label f adj hx hy rfl) pc,?_,?_⟩
  · intro t
    have one : (incoming H e old t).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨nx,hx'⟩ := mem_filter.mp hx
      obtain ⟨ny,hy'⟩ := mem_filter.mp hy
      have ax := (H.mem_neighborFinset ..).mp nx
      have ay := (H.mem_neighborFinset ..).mp ny
      apply clean_unique_incoming H label f ax.symm ay.symm
      · change old x = some (SimultaneousSeed.edgeLabel H e x t)
        rw [SimultaneousSeed.edgeLabel_symm H e x t ax.symm]
        simpa [edgeColorAt,SimultaneousSeed.edgeLabel,ax] using hx'
      · change old y = some (SimultaneousSeed.edgeLabel H e y t)
        rw [SimultaneousSeed.edgeLabel_symm H e y t ay.symm]
        simpa [edgeColorAt,SimultaneousSeed.edgeLabel,ay] using hy'
    have h := OverlaySeed.incoming_bound H old core e t
    omega
  · intro v dense
    exact Nat.le_of_not_gt (fun loss => success v ⟨dense,loss⟩)
end MolloyReed.BlankPairFinish
end
section
namespace MolloyReed.SeparatedCliqueExtension
open Finset IndependentExtension SparseBatches
open scoped Classical
universe u
section Ordinary
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
def Routes (δ : ℝ) (c : V → Option (Fin (d+1))) (v : V) : Prop :=
  MixedExtensionFinish.target δ d ≤ MixedExtensionFinish.guaranteed G c v ∨
  δ*((d+1:ℕ):ℝ)^2 ≤ (MixedExtensionWitness.mass (MixedExtensionFinish.opportunity G c v):ℝ) ∨
  δ*((d+1:ℕ):ℝ)^3 ≤ (BlankPairWitness.mass G (BlankPairFinish.legal G c) v:ℝ)
end Ordinary
end MolloyReed.SeparatedCliqueExtension
end
section
namespace MolloyReed.CoreBoundaryLimits
open Finset SparseBatches PersistentReserve MixedExtensionFinish MixedExtensionWitness
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} (c : V → Option (Fin k))
def blank (v : V) := holes (G.neighborFinset v) c
def colored (v : V) := G.neighborFinset v \ blank G c v
omit [DecidableEq V] in
theorem mem_list (v : V) (a : Fin k) :
    a ∈ available G c v ↔ a ∉ used (G.neighborFinset v) c := by
  simp [available,mem_used]
omit [DecidableEq V] in
theorem list_size (v : V) :
    (available G c v).card = k-(used (G.neighborFinset v) c).card := by
  have E : available G c v = univ \ used (G.neighborFinset v) c := by ext a; simp [mem_list]
  rw [E,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
theorem mixed_mass (v : V) :
    mass (opportunity G c v) =
      ∑ x ∈ blank G c v, (available G c x \ available G c v).card := by
  classical
  change (∑ a, (univ.bipartiteBelow (opportunity G c v) a).card) = _
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) (opportunity G c v)]
  conv_rhs => rw [show blank G c v = univ.filter (· ∈ blank G c v) by ext; simp, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ blank G c v
  · have eq : univ.bipartiteAbove (opportunity G c v) x = available G c x \ available G c v := by
      have h := mem_filter.mp hx
      ext a
      simp [Finset.bipartiteAbove,opportunity,(G.mem_neighborFinset ..).mp h.1,h.2,mem_list,and_comm]
    simpa [hx] using congrArg card eq
  · have no : univ.bipartiteAbove (opportunity G c v) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have p := (mem_filter.mp ha).2
      exact hx (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr p.1,p.2.1⟩)
    simp [hx,no]
theorem used_le_colored (v : V) : (used (G.neighborFinset v) c).card ≤ (colored G c v).card := by
  have eq : used (G.neighborFinset v) c = used (colored G c v) c := by
    ext a
    simp only [mem_used]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,mem_sdiff.mpr ⟨hx,fun m => by have blank := (mem_filter.mp m).2; simp [h] at blank⟩,h⟩
    · rintro ⟨x,hx,h⟩; exact ⟨x,(mem_sdiff.mp hx).1,h⟩
  rw [eq]; exact (card_eraseNone_le _).trans card_image_le
end MolloyReed.CoreBoundaryLimits
end
section
namespace MolloyReed.ThinBoundaryFinish
open Finset SparseBatches SeparatedCliqueExtension
abbrev EdgeProper {V : Type} (G : SimpleGraph V) {C : Type} (e : G.edgeSet → C) : Prop :=
  ∀ a b : G.edgeSet, a ≠ b → (∃ t, t ∈ (a:Sym2 V) ∧ t ∈ (b:Sym2 V)) → e a ≠ e b
end MolloyReed.ThinBoundaryFinish
end
section
namespace MolloyReed.GeometricSampling
open Finset LocalAvoidance
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
def hits (N : Finset V) (S : Finset (Fin q)) (f : V → Fin q) :=
  (N.filter fun x => f x ∈ S).card
private theorem product_moment (hq : 0 < q) (N : Finset V) (S : Finset (Fin q)) (w : ℝ) (hw : 0 ≤ w) :
    (∑ f : V → Fin q, w^(hits N S f)) ≤
      Fintype.card (V → Fin q) * Real.exp ((w-1)*((N.card:ℝ)*S.card/q)) := by
  classical
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  let t := (w-1)*(S.card:ℝ)/q
  let g (x : V) (a : Fin q) : ℝ := if x ∈ N ∧ a ∈ S then w else 1
  let m (x : V) : ℝ := if x ∈ N then Real.exp t else 1
  have one (f : V → Fin q) : w^(hits N S f) = ∏ x, g x (f x) := by
    change _ = ∏ x, (if x ∈ N ∧ f x ∈ S then w else 1)
    rw [←prod_filter]
    have eq : univ.filter (fun x : V => x ∈ N ∧ f x ∈ S) = N.filter (fun x => f x ∈ S) := by
      ext x
      simp
    simp [eq,hits]
  have each (x : V) : (∑ a : Fin q, g x a) ≤ (q:ℝ)*m x := by
    by_cases h : x ∈ N
    · have value (a : Fin q) : g x a = 1 + (if a ∈ S then w-1 else 0) := by
        by_cases ha : a ∈ S <;> simp [g,h,ha]
      have sum : (∑ a : Fin q, g x a) = (q:ℝ) + (S.card:ℝ)*(w-1) := by
        simp_rw [value]
        rw [sum_add_distrib,←sum_filter]
        simp
        ring
      have scaled : (q:ℝ)*t = (S.card:ℝ)*(w-1) := by dsimp [t]; field_simp
      rw [sum,show m x = Real.exp t by simp [m,h],←scaled]
      calc
        _ = (q:ℝ)*(t+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) qp.le
    · simp [g,m,h]
  have product : (∏ x : V,m x) = Real.exp ((N.card:ℝ)*t) := by
    unfold m
    rw [←prod_filter]
    simp [Real.exp_nat_mul]
  have total : (∑ f : V → Fin q, ∏ x, g x (f x)) = ∏ x, ∑ a : Fin q,g x a := by
    simpa using (prod_univ_sum (fun _ : V => (univ : Finset (Fin q))) g).symm
  calc
    _ = ∑ f : V → Fin q, ∏ x, g x (f x) := sum_congr rfl (fun f _ => one f)
    _ = _ := total
    _ ≤ ∏ x : V, (q:ℝ)*m x := by
      apply prod_le_prod _ (fun x _ => each x)
      exact fun _ _ => sum_nonneg (fun _ _ => by dsimp [g]; split_ifs <;> positivity)
    _ = _ := by
      rw [prod_mul_distrib,product]
      simp only [prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      congr 2
      dsimp [t]
      ring
private theorem markov_real (N : Finset V) (S : Finset (Fin q)) (hq : 0 < q) (w : ℝ) (hw : 0 ≤ w)
    (B : Finset (V → Fin q)) (a : ℝ)
    (point : ∀ f ∈ B, a * Real.exp ((w-1)*((N.card:ℝ)*S.card/q)) ≤ w^(hits N S f)) :
    (B.card:ℝ)*a ≤ Fintype.card (V → Fin q) := by
  let scale := Real.exp ((w-1)*((N.card:ℝ)*S.card/q))
  have pos : 0 < scale := Real.exp_pos _
  have bound : ((B.card:ℝ)*a)*scale ≤ Fintype.card (V → Fin q)*scale := calc
    _ = ∑ _f ∈ B, a*scale := by simp [mul_assoc]
    _ ≤ ∑ f ∈ B,w^(hits N S f) := sum_le_sum point
    _ ≤ ∑ f : V → Fin q,w^(hits N S f) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => pow_nonneg hw _)
    _ ≤ _ := product_moment hq N S w hw
  exact le_of_mul_le_mul_right bound pos
private theorem markov_count (N : Finset V) (S : Finset (Fin q)) (hq : 0 < q) (w : ℝ) (hw : 0 ≤ w)
    (B : Finset (V → Fin q)) (H : ℕ)
    (point : ∀ f ∈ B, (2:ℝ)^H * Real.exp ((w-1)*((N.card:ℝ)*S.card/q)) ≤ w^(hits N S f)) :
    B.card*2^H ≤ Fintype.card (V → Fin q) := by
  exact_mod_cast markov_real N S hq w hw B ((2:ℝ)^H) point
theorem upper_count (hq : 0 < q) (N : Finset V) (S : Finset (Fin q)) (H : ℕ) :
    (univ.filter (fun f : V → Fin q => 2*N.card*S.card+q*H < q*hits N S f)).card*2^H ≤
      Fintype.card (V → Fin q) := by
  classical
  apply markov_count N S hq 2 (by norm_num)
  intro f hf
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have bound : 2*(N.card:ℝ)*S.card + (q:ℝ)*H ≤ (q:ℝ)*hits N S f := by
    exact_mod_cast (mem_filter.mp hf).2.le
  let μ := (N.card:ℝ)*S.card/q
  have μpos : 0 ≤ μ := by dsimp [μ]; positivity
  have scaled : μ*(q:ℝ) = (N.card:ℝ)*S.card := div_mul_cancel₀ _ qp.ne'
  have large : 2*μ+(H:ℝ) ≤ hits N S f := by
    apply le_of_mul_le_mul_right (a := (q:ℝ)) _ qp
    nlinarith only [bound,scaled]
  have logpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have twice : 1 ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ex (n : ℕ) : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
    simp [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [ex,ex,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (H:ℝ)*Real.log 2 + (2-1)*μ ≤ (hits N S f:ℝ)*Real.log 2
  have a := mul_le_mul_of_nonneg_right large logpos
  have b := mul_le_mul_of_nonneg_right twice μpos
  linarith
theorem lower_count (hq : 0 < q) (N : Finset V) (S : Finset (Fin q)) (H : ℕ) :
    (univ.filter (fun f : V → Fin q => 2*q*hits N S f+2*q*H < N.card*S.card)).card*2^H ≤
      Fintype.card (V → Fin q) := by
  classical
  apply markov_count N S hq (1/2) (by norm_num)
  intro f hf
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have bound : 2*(q:ℝ)*hits N S f + 2*(q:ℝ)*H ≤ (N.card:ℝ)*S.card := by
    exact_mod_cast (mem_filter.mp hf).2.le
  let μ := (N.card:ℝ)*S.card/q
  have scaled : μ*(q:ℝ) = (N.card:ℝ)*S.card := div_mul_cancel₀ _ qp.ne'
  have small : (hits N S f:ℝ)+(H:ℝ) ≤ μ/2 := by
    apply le_of_mul_le_mul_right (a := (q:ℝ)) _ qp
    nlinarith only [bound,scaled]
  have logle : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have eH : (2:ℝ)^H = Real.exp ((H:ℝ)*Real.log 2) := by
    simp [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have eh : (1/2:ℝ)^(hits N S f) = Real.exp ((hits N S f:ℝ)*(-Real.log 2)) := by
    simp [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [eH,eh,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (H:ℝ)*Real.log 2 + (1/2-1)*μ ≤ (hits N S f:ℝ)*(-Real.log 2)
  have h := mul_le_mul_of_nonneg_left logle
    (by positivity : 0 ≤ (hits N S f:ℝ)+(H:ℝ))
  linarith
theorem simultaneous_sets {J : Type*} [Fintype J] [DecidableEq J]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (degree : ∀ v, G.degree v ≤ d)
    (N : V → J → Finset V) (sub : ∀ v j, N v j ⊆ G.neighborFinset v)
    (q : ℕ) (hq : 0 < q) (S : J → Finset (Fin q)) (H : ℕ)
    (room : 8*(Fintype.card J+1)*(d+1)^2 ≤ 2^H) :
    ∃ f : V → Fin q, ∀ v j, let X := ((N v j).filter (fun x => f x ∈ S j)).card
      (q*X ≤ 2*(N v j).card*(S j).card + q*H) ∧ ((N v j).card*(S j).card ≤ 2*q*X + 2*q*H) := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let Ω := V → Fin q
  let M := Fintype.card Ω
  let D := (d+1)^2
  let P := Fintype.card J
  let upper (v : V) (j : J) := univ.filter (fun f : Ω =>
    2*(N v j).card*(S j).card + q*H < q*hits (N v j) (S j) f)
  let lower (v : V) (j : J) := univ.filter (fun f : Ω =>
    2*q*hits (N v j) (S j) f + 2*q*H < (N v j).card*(S j).card)
  let event (v : V) := univ.biUnion (fun j => upper v j ∪ lower v j)
  let near (v : V) := (G.neighborFinset v).biUnion (fun x => G.neighborFinset x)
  have cardEvent (v : V) : (event v).card*2^H ≤ P*(2*M) := calc
    _ ≤ (∑ j : J, (upper v j ∪ lower v j).card)*2^H :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ j : J, (upper v j ∪ lower v j).card*2^H := sum_mul ..
    _ ≤ ∑ _j : J, 2*M := by
      apply sum_le_sum
      intro j _
      calc
        _ ≤ ((upper v j).card+(lower v j).card)*2^H := Nat.mul_le_mul_right _ (card_union_le ..)
        _ = (upper v j).card*2^H + (lower v j).card*2^H := Nat.add_mul ..
        _ ≤ M+M := Nat.add_le_add (upper_count hq (N v j) (S j) H) (lower_count hq (N v j) (S j) H)
        _ = _ := by ring
    _ = _ := by simp [P]
  have Dpos : 0 < D := by dsimp [D]; positivity
  let bound := M/(4*D)
  have sz (v : V) : (event v).card ≤ bound := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*D)).mpr
    apply Nat.le_of_mul_le_mul_right (c := 2*(P+1)) _ (by positivity)
    calc
      _ = (event v).card * (8*(P+1)*D) := by ring
      _ ≤ (event v).card*2^H := Nat.mul_le_mul_left _ room
      _ ≤ P*(2*M) := cardEvent v
      _ ≤ M*(2*(P+1)) := by nlinarith
  have nearSz (v : V) : (near v).card ≤ D := by
    have small (x : V) : (G.neighborFinset x).card ≤ d := (G.card_neighborFinset_eq_degree x).trans_le (degree x)
    have h := (card_biUnion_le_card_mul (G.neighborFinset v) (fun x => G.neighborFinset x) d
      (fun x _ => small x)).trans (Nat.mul_le_mul_right _ (small v))
    exact h.trans (by dsimp [D]; nlinarith)
  have support (v : V) : DependsOn (G.neighborFinset v) (fun f : Ω => f ∈ event v) := by
    intro f g agree
    have count (j : J) : hits (N v j) (S j) f = hits (N v j) (S j) g := by
      unfold hits
      exact congrArg card (filter_congr (fun x hx => by rw [agree x (sub v j hx)]))
    simp only [event,mem_biUnion,mem_univ,true_and,mem_union,upper,lower,mem_filter,count]
  have separate (v t : V) (_ : t ≠ v) (out : t ∉ near v) : Disjoint (G.neighborFinset v) (G.neighborFinset t) := by
    apply disjoint_left.mpr
    intro x h1 h2
    exact out (mem_biUnion.mpr ⟨x,h1,(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp h2).symm⟩)
  have load : 4*(D*bound) ≤ M := by
    have h := Nat.div_mul_le_self M (4*D)
    change bound*(4*D) ≤ M at h
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have rare : 2*bound < M := by
    have pos : 0 < M := Fintype.card_pos
    by_cases zero : bound=0
    · omega
    have mul := Nat.mul_le_mul_right bound (show 4 ≤ 4*D by omega)
    rw [←Nat.mul_assoc] at load
    omega
  obtain ⟨f,avoids⟩ := exists_avoiding_local event (fun v => G.neighborFinset v) near support separate bound D sz nearSz rare load
  refine ⟨f,fun v j => ⟨?_,?_⟩⟩
  · apply Nat.le_of_not_gt
    exact fun h => avoids v (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)
  · apply Nat.le_of_not_gt
    exact fun h => avoids v (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)
end MolloyReed.GeometricSampling
end
section
namespace MolloyReed.ThinRepetitions
open Finset PersistentReserve
open scoped Classical
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
private theorem sample (d q H : ℕ) (degree : ∀ v, G.degree v ≤ d) (hq : 0 < q)
    (room : 24*(d+1)^2 ≤ 2^H) (S : V → Finset V) (sub : ∀ v, S v ⊆ G.neighborFinset v) :
    ∃ A : Finset V, ∀ v, q*(G.neighborFinset v ∩ A).card ≤ 2*d+q*H ∧
      (S v).card ≤ 2*q*(S v ∩ A).card + 2*q*H := by
  let N (v : V) (j : Bool) := if j then S v else G.neighborFinset v
  let cut (_ : Bool) : Finset (Fin q) := {⟨0,hq⟩}
  have small (v : V) (j : Bool) : N v j ⊆ G.neighborFinset v := by
    cases j <;> simp [N,sub]
  obtain ⟨f,success⟩ := GeometricSampling.simultaneous_sets G d degree N small q hq cut H (by simpa using room)
  let A := univ.filter (fun x => f x = ⟨0,hq⟩)
  have eq (Z : Finset V) (j : Bool) : Z.filter (fun x => f x ∈ cut j) = Z ∩ A := by
    ext; simp [cut,A]
  refine ⟨A,fun v => ⟨?_,?_⟩⟩
  · have h := (success v false).1
    rw [←eq (G.neighborFinset v) false]
    simp only [N,Bool.false_eq_true,if_false,cut,card_singleton,mul_one] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((G.card_neighborFinset_eq_degree v).trans_le (degree v))) _)
  · have h := (success v true).2
    rw [←eq (S v) true]
    simpa only [N,if_true,cut,card_singleton,mul_one] using h
omit [Fintype V] [Fintype C] in
private theorem choose_pair (Z : Finset V) (c : V → Option C) (a : repeated Z c) :
    ∃ x y : V, x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ c x = some a.val ∧ c y = some a.val := by
  let W := Z.filter (fun x => c x = some a.val)
  have many : 2 ≤ W.card := (mem_filter.mp a.property).2
  have pair : ∃ x ∈ W, ∃ y ∈ W, x ≠ y := by
    by_contra! single
    have := card_le_one.mpr single
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := pair
  obtain ⟨xZ,cx⟩ := mem_filter.mp hx
  obtain ⟨yZ,cy⟩ := mem_filter.mp hy
  exact ⟨x,y,xZ,yZ,ne,cx,cy⟩
omit [Fintype V] in
private theorem filtered_image_bound {I : Type} [DecidableEq I] (S : Finset I) (f : I → V) (A : Finset V) :
    (S.image f ∩ A).card ≤ (S.filter (fun i => f i ∈ A)).card := by
  apply (card_le_card (show S.image f ∩ A ⊆ (S.filter (fun i => f i ∈ A)).image f from ?_)).trans card_image_le
  intro x hx
  obtain ⟨im,hit⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp im
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hit⟩,rfl⟩
omit [Fintype C] in
theorem thin (d q H : ℕ) (degree : ∀ v, G.degree v ≤ d) (hq : 0 < q)
    (room : 24*(d+1)^2 ≤ 2^H) (core c : V → Option C) (_ext : SparseBatches.Extends c core) :
    ∃ U : Finset V, let p (x : V) := if x ∈ U then c x else core x
      ∀ v, q*(G.neighborFinset v ∩ U).card ≤ 4*d+2*q*H ∧
        (repeated (G.neighborFinset v) c).card ≤ (2*q)^2*(repeated (G.neighborFinset v) p).card +
          ((2*q)^2+2*q)*H := by
  let N := G.neighborFinset
  let R (v : V) := repeated (N v) c
  choose X Y xN yN ne cx cy using fun v (a : R v) => choose_pair (N v) c a
  have xInj (v : V) : Function.Injective (X v) := by
    intro a b eq
    exact Subtype.ext (Option.some.inj ((cx v a).symm.trans ((congrArg c eq).trans (cx v b))))
  have yInj (v : V) : Function.Injective (Y v) := by
    intro a b eq
    exact Subtype.ext (Option.some.inj ((cy v a).symm.trans ((congrArg c eq).trans (cy v b))))
  let first (v : V) := univ.image (X v)
  have firstSub (v : V) : first v ⊆ N v := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact xN v a
  obtain ⟨A,pass₁⟩ := sample G d q H degree hq room first firstSub
  let I (v : V) := univ.filter (fun a : R v => X v a ∈ A)
  have firstCount (v : V) : (R v).card ≤ 2*q*(I v).card+2*q*H := by
    have h := (pass₁ v).2
    have size : (first v).card = (R v).card := by simp [first,card_image_of_injective _ (xInj v)]
    rw [size] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (filtered_image_bound univ (X v) A)) _)
  let second (v : V) := (I v).image (Y v)
  have secondSub (v : V) : second v ⊆ N v := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact yN v a
  obtain ⟨B,pass₂⟩ := sample G d q H degree hq room second secondSub
  let U := A ∪ B
  let p (x : V) := if x ∈ U then c x else core x
  refine ⟨U,fun v => ⟨?_,?_⟩⟩
  · have union : (N v ∩ U).card ≤ (N v ∩ A).card+(N v ∩ B).card := by
      rw [show N v ∩ U = (N v ∩ A) ∪ (N v ∩ B) by ext; simp [U,and_or_left]]
      exact card_union_le ..
    have h := Nat.mul_le_mul_left q union
    rw [Nat.mul_add] at h
    have h₁ := (pass₁ v).1
    have h₂ := (pass₂ v).1
    change q*(N v ∩ A).card ≤ _ at h₁
    change q*(N v ∩ B).card ≤ _ at h₂
    change q*(N v ∩ U).card ≤ _
    nlinarith only [h,h₁,h₂]
  · let J := (I v).filter (fun a => Y v a ∈ B)
    have survives : J.card ≤ (repeated (N v) p).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro a ha
      obtain ⟨hi,yB⟩ := mem_filter.mp ha
      have xA := (mem_filter.mp hi).2
      have px : p (X v a) = some a.val := by simpa [p,U,xA] using cx v a
      have py : p (Y v a) = some a.val := by simpa [p,U,yB] using cy v a
      apply mem_filter.mpr
      refine ⟨mem_used.mpr ⟨X v a,xN v a,px⟩,?_⟩
      have both : ({X v a,Y v a} : Finset V) ⊆ (N v).filter (fun z => p z = some a.val) :=
        insert_subset (mem_filter.mpr ⟨xN v a,px⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨yN v a,py⟩))
      simpa [ne v a] using card_le_card both
    have h₂ := (pass₂ v).2
    have size : (second v).card = (I v).card := card_image_of_injective _ (yInj v)
    rw [size] at h₂
    have kept : (second v ∩ B).card ≤ (repeated (N v) p).card :=
      (filtered_image_bound (I v) (Y v) B).trans survives
    have bound := h₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ kept) _)
    have expanded := Nat.mul_le_mul_left (2*q) bound
    change (R v).card ≤ (2*q)^2*(repeated (N v) p).card+((2*q)^2+2*q)*H
    nlinarith only [firstCount v,expanded]
end MolloyReed.ThinRepetitions
end
section
namespace MolloyReed.ThinSeedBudget
open MixedExtensionFinish
private theorem target_scale {δ : ℝ} (pos : 0 < δ) :
    ∃ A K : ℕ, 0<A ∧ ∀ d ≥ K, d ≤ A*target δ d := by
  let β := δ/(3*2^60)
  have bp : 0 < β := by dsimp [β]; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (1/β)
  have qp : 0 < q := by exact_mod_cast (div_pos (by norm_num) bp).trans hq
  have scale : (1:ℝ) ≤ q * β := ((div_lt_iff₀ bp).mp hq).le
  refine ⟨2*q,q,by omega,?_⟩
  intro d hd
  have div : d/q ≤ target δ d := by
    apply Nat.le_floor
    calc _ ≤ ((d/q:ℕ):ℝ)*((q:ℝ)*β) := by
           simpa using mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (d/q) : (0:ℝ) ≤ _)
         _ = (((d/q:ℕ):ℝ)*q)*β := by ring
         _ ≤ (d:ℝ)*β := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self d q) bp.le
         _ ≤ _ := by change _ ≤ β*((d+1:ℕ):ℝ); push_cast; nlinarith
  have one : 1 ≤ d/q := Nat.div_pos hd qp
  have up := Nat.lt_mul_div_succ d qp
  calc d ≤ q*(d/q+1) := up.le
       _ ≤ q*(d/q+d/q) := Nat.mul_le_mul_left q (by omega)
       _ = (2*q)*(d/q) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ div
private theorem cube_le_pow {n : ℕ} (h : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    calc (n+1)^3 ≤ 2*n^3 := by nlinarith [Nat.zero_le ((n-10)^2),Nat.mul_le_mul_right (n^2) hn,
                                                    Nat.mul_le_mul_right n hn]
         _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih
private theorem room {B d : ℕ} (bp : 0<B) (big : B*(96*B^2+10) ≤ d) :
    24*(d+1)^2 ≤ 2^(d/B) := by
  let n := d/B
  have lower : 96*B^2+10 ≤ n := (Nat.le_div_iff_mul_le bp).mpr (by simpa [Nat.mul_comm] using big)
  have cap : d+1 ≤ B*(2*n) := by
    have lt : d < B*(n+1) := Nat.lt_mul_div_succ d bp
    exact (show d+1 ≤ B*(n+1) by omega).trans (Nat.mul_le_mul_left B (by omega))
  calc 24*(d+1)^2 ≤ 24*(B*(2*n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
       _ = (96*B^2)*n^2 := by ring
       _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
       _ = n^3 := by ring
       _ ≤ _ := cube_le_pow (by omega)
theorem parameters {δ : ℝ} (pos : 0 < δ) (Q : ℕ) (Qp : 0<Q) :
    ∃ K P : ℕ, 0<P ∧ ∀ d ≥ K, ∃ q H : ℕ, 0<q ∧ 24*(d+1)^2 ≤ 2^H ∧
      (∀ n, q*n ≤ 4*d+2*q*H → n+d/(4*Q) ≤ d/Q) ∧
      d/P ≤ target δ d ∧ ∀ r b, target δ d ≤ r →
        r ≤ (2*q)^2*b + ((2*q)^2+2*q)*H → d/P ≤ b := by
  obtain ⟨A,K,Ap,linear⟩ := target_scale pos
  let q := 16*Q
  let C := (2*q)^2
  let E := C+2*q
  let B := max q (2*A*E)
  let P := 2*A*C
  have qp : 0<q := by dsimp [q]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  have Bp : 0<B := lt_of_lt_of_le qp (le_max_left ..)
  have Pp : 0<P := by dsimp [P]; positivity
  refine ⟨max K (max P (B*(96*B^2+10))),P,Pp,?_⟩
  intro d hd
  let H := d/B
  have huge : B*(96*B^2+10) ≤ d := by omega
  have a := linear d (by omega)
  have cost : B*H ≤ d := by simpa [H,Nat.mul_comm] using Nat.div_mul_le_self d B
  have first : q*H ≤ d := (Nat.mul_le_mul_right H (le_max_left ..)).trans cost
  have second : (2*A*E)*H ≤ d := (Nat.mul_le_mul_right H (le_max_right ..)).trans cost
  have floor {w : ℕ} (bound : d ≤ P*w) : d/P ≤ w := calc
    _ ≤ (P*w)/P := Nat.div_le_div_right bound
    _ = _ := by simp [Nat.mul_comm,Pp]
  refine ⟨q,H,qp,room Bp huge,?_,?_,?_⟩
  · intro n sparse
    apply (Nat.le_div_iff_mul_le Qp).mpr
    have e : (16*Q)*n ≤ 6*d := by
      change q*n ≤ _; nlinarith only [sparse,first]
    have div := Nat.div_mul_le_self d (4*Q)
    nlinarith only [e,div]
  · apply floor
    apply a.trans
    apply Nat.mul_le_mul_right
    dsimp [P]; nlinarith only [Nat.mul_le_mul_left A (show 1 ≤ C by omega)]
  · intro r b tr rb
    apply floor
    change r ≤ C*b+E*H at rb
    have main : d ≤ A*(C*b+E*H) := a.trans (Nat.mul_le_mul_left A (tr.trans rb))
    dsimp [P]
    nlinarith only [main,second]
end MolloyReed.ThinSeedBudget
end
section
namespace MolloyReed.ThinCoreSeed
open Finset SparseBatches IndependentExtension MixedExtensionFinish SeparatedCliqueExtension
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
omit [Fintype C] [DecidableEq V] in
theorem incoming_mono (e : G.edgeSet → C) {p c : V → Option C} (ext : Extends c p) (t : V) :
    incoming G e p t ⊆ incoming G e c t := by
  intro x hx
  obtain ⟨near,hit⟩ := mem_filter.mp hx
  have adj := (G.mem_neighborFinset ..).mp near
  exact mem_filter.mpr ⟨near,by rw [edgeColorAt,dif_pos adj] at hit ⊢; exact ext x _ hit⟩
theorem palette_loss (old p : V → Option C) (U : Finset V) (same : ∀ x∉U, p x=old x) (v : V) :
    (available G old v).card ≤ (available G p v).card+(G.neighborFinset v ∩ U).card := by
  let L := available G old v
  let A := available G p v
  let N := G.neighborFinset v ∩ U
  have sub : L \ A ⊆ PersistentReserve.used N p := by
    intro a ha
    obtain ⟨lo,unavailable⟩ := mem_sdiff.mp ha
    have ex : ∃ x, G.Adj v x ∧ p x=some a := by
      by_contra! h
      exact unavailable (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨x,adj,hx⟩ := ex
    have inside : x∈U := by
      by_contra off
      exact (mem_filter.mp lo).2 x adj ((same x off).symm.trans hx)
    exact PersistentReserve.mem_used.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,inside⟩,hx⟩
  have bound : (L \ A).card ≤ N.card := (card_le_card sub).trans
    ((card_eraseNone_le _).trans card_image_le)
  have size := card_sdiff_add_card_inter L A
  have small : (L ∩ A).card ≤ A.card := card_le_card inter_subset_right
  change L.card ≤ A.card+N.card
  omega
theorem prepare {δ : ℝ} (pos : 0<δ) (Q : ℕ) (Qp : 0<Q) :
    ∃ K P : ℕ, 0<P ∧ 8*P≤K ∧ 8*(4*Q)≤K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), K≤d → (∀ v, G.degree v≤d) → ∀ e : G.edgeSet → Fin (d+1),
      (∀ a b : G.edgeSet, a≠b → (∃ t, t∈(a:Sym2 V) ∧ t∈(b:Sym2 V)) → e a≠e b) →
      ∀ core : V → Option (Fin (d+1)), ProperPartial G core →
      ∃ (p : V → Option (Fin (d+1))) (U : Finset V), Extends p core ∧ ProperPartial G p ∧
        (∀ x∉U, p x=core x) ∧ (∀ t, (incoming G e p t).card ≤ (incoming G e core t).card+1) ∧
        (∀ v, (G.neighborFinset v ∩ U).card + d/(4*Q) ≤ d/Q) ∧
        ∀ w : V → Option (Fin (d+1)), Extends w p → ∀ v, Routes G δ core v →
          d/P ≤ {a | ∀ x, G.Adj v x → w x≠some a}.ncard := by
  obtain ⟨K,P,Pp,par⟩ := ThinSeedBudget.parameters pos Q Qp
  obtain ⟨J,seed⟩ := BlankPairFinish.three_route_seed pos
  let M := max (max K J) (max (8*P) (8*(4*Q)))
  refine ⟨M,P,Pp,by dsimp [M]; omega,by dsimp [M]; omega,?_⟩
  intro W _ _ H _ d hd deg e edge core proper
  obtain ⟨q,h,qp,room,cap,quota,reduce⟩ := par d (by dsimp [M] at hd; omega)
  obtain ⟨c,keep,pc,load,reps⟩ := seed H d (by dsimp [M] at hd; omega) deg e edge core proper
  obtain ⟨U,thin⟩ := ThinRepetitions.thin H d q h deg qp room core c keep
  let p (x : W) := if x∈U then c x else core x
  have keepP : Extends p core := by
    intro x a old
    by_cases h : x∈U <;> simp [p,h,old,keep x a old]
  have sub : Extends c p := by
    intro x a val
    by_cases h : x∈U
    · simpa [p,h] using val
    · exact keep x a (by simpa [p,h] using val)
  refine ⟨p,U,keepP,fun x y a adj hx hy => pc x y a adj (sub x a hx) (sub y a hy),
    fun x hx => by simp [p,hx],fun t => (card_le_card (incoming_mono H e sub t)).trans (load t),
    fun v => cap _ (thin v).1,?_⟩
  intro w ext v good
  rcases good with old | many
  · exact quota.trans (old.trans (guaranteed_le H core w v (fun x a ha => ext x a (keepP x a ha))))
  · have retained := reduce _ _ (reps v many) (thin v).2
    exact retained.trans ((Nat.le_add_left _ _).trans (SimultaneousSeed.reserve_at_center H v (deg v) p w ext))
end MolloyReed.ThinCoreSeed
end
section
namespace MolloyReed.ExceptionalSlack
open Finset IndependentExtension SparseBatches
open scoped Classical
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def rivals (T : Finset V) (L : V → Finset C) (x : V) (A : Finset C) :=
  T.filter (fun y => G.Adj x y ∧ ∃ a ∈ A, a ∈ L y)
theorem reserve_for_list (old p : V → Option C) (T : Finset V) (L : V → Finset C)
    (same : ∀ y ∉ T, p y = old y) (written : ∀ y ∈ T, ∀ a, p y = some a → a ∈ L y)
    (x : V) (fresh : ∀ a ∈ L x, ∀ y, G.Adj x y → old y ≠ some a) (A : Finset C) (sub : A ⊆ L x) :
    A.card - (rivals G T L x A).card ≤ (L x ∩ available G p x).card := by
  classical
  let live := available G p x
  let R := rivals G T L x A
  have missed : A \ live ⊆ PersistentReserve.used R p := by
    intro a ha
    obtain ⟨inA,no⟩ := mem_sdiff.mp ha
    have sight : ∃ y, G.Adj x y ∧ p y = some a := by
      by_contra! h
      exact no (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨y,xy,matchColor⟩ := sight
    have yT : y ∈ T := by
      by_contra outside
      exact fresh a (sub inA) y xy ((same y outside).symm.trans matchColor)
    exact PersistentReserve.mem_used.mpr ⟨y,mem_filter.mpr
      ⟨yT,xy,a,inA,written y yT a matchColor⟩,matchColor⟩
  have size := (card_le_card missed).trans ((card_eraseNone_le _).trans card_image_le)
  have split := card_sdiff_add_card_inter A live
  have remain : (A ∩ live).card ≤ (L x ∩ live).card := card_le_card (inter_subset_inter sub (fun _ z => z))
  change (A \ live).card ≤ R.card at size
  change A.card - R.card ≤ (L x ∩ live).card
  omega
variable [Inhabited C]
theorem color_selected (q : ℕ) (hq : 0 < q) (d : ℕ) (hd : 8*q ≤ d)
    (e : G.edgeSet → C) (degree : ∀ x, G.degree x ≤ d)
    (edge : ∀ a b : G.edgeSet, a ≠ b → (∃ t, t ∈ (a:Sym2 V) ∧ t ∈ (b:Sym2 V)) → e a ≠ e b)
    (old : V → Option C) (proper : ProperPartial G old) (T : Finset V) (blank : ∀ x ∈ T, old x = none)
    (L : V → Finset C) (fresh : ∀ x ∈ T, ∀ a ∈ L x, ∀ y, G.Adj x y → old y ≠ some a)
    (room : ∀ x ∈ T, ∃ A ⊆ L x, (rivals G T L x A).card + d/q ≤ A.card) :
    ∃ c : V → Option C, Extends c old ∧ ProperPartial G c ∧
      (∀ x ∉ T, c x = old x) ∧ (∀ x ∈ T, ∃ a ∈ L x, c x = some a) ∧
      ∀ t, (incoming G e c t).card ≤ (incoming G e old t).card + 2^(8*(8*q)+8) := by
  classical
  let r := d/(8*q)
  have rpos : 0 < r := Nat.div_pos hd (by omega)
  have reserve : 8*r ≤ d/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc (8*r)*q = r*(8*q) := by ac_rfl
         _ ≤ _ := Nat.div_mul_le_self d _
  let m := 2^(8*(8*q)+8)
  obtain ⟨layer,cap⟩ := LocalPartition.exists_neighborhood_partition (q := 8*q) (by omega) G d hd degree
  let Good (n : ℕ) (p : V → Option C) := ProperPartial G p ∧ (∀ x ∉ T, p x = old x) ∧
    (∀ x ∈ T, p x = none ↔ n ≤ (layer x).val) ∧ (∀ x ∈ T, ∀ a, p x = some a → a ∈ L x) ∧
    ∀ t, (incoming G e p t).card ≤ (incoming G e old t).card+n
  have build (n : ℕ) : ∃ p, Good n p := by
    induction n with
    | zero =>
      refine ⟨old,proper,fun _ _ => rfl,fun x hx => by simp [blank x hx],?_,fun _ => by simp⟩
      intro x hx a painted
      simp [blank x hx] at painted
    | succ n ih =>
      obtain ⟨p,pc,off,state,written,load⟩ := ih
      let S := T.filter (fun x => (layer x).val=n)
      let lists (x : V) := L x ∩ available G p x
      have enough (x : V) (hx : x ∈ S) : 8*r ≤ (lists x).card := by
        have xT := (mem_filter.mp hx).1
        obtain ⟨A,sub,slack⟩ := room x xT
        apply reserve.trans
        apply le_trans _ (reserve_for_list G old p T L off written x (fresh x xT) A sub)
        omega
      have sparse (t : V) : (S.filter (G.Adj t)).card ≤ r := by
        by_cases hn : n < m
        · apply (card_le_card ?_).trans (cap t ⟨n,hn⟩)
          intro x hx
          obtain ⟨xs,tx⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr tx,Fin.ext (mem_filter.mp xs).2⟩
        · have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
            hn (((mem_filter.mp hx).2) ▸ (layer x).isLt))
          simp [empty]
      obtain ⟨f,member,ap,one⟩ := eight_r_sparse_choice G e edge r rpos S lists enough sparse
      let c (x : V) := if x ∈ S then some (f x) else p x
      have avoid (x : V) (hx : x ∈ S) (y : V) (xy : G.Adj x y) :
          p y ≠ some (f x) := (mem_filter.mp (mem_inter.mp (member x hx)).2).2 y xy
      refine ⟨c,?_,?_,?_,?_,?_⟩
      · intro x y a xy cx cy
        by_cases xs : x ∈ S <;> by_cases ys : y ∈ S
        · exact ap x xs y ys xy ((Option.some.inj (by simpa [c,xs] using cx)).trans
            (Option.some.inj (by simpa [c,ys] using cy)).symm)
        · have eq : f x = a := by simpa [c,xs] using cx
          exact avoid x xs y xy (by simpa [c,ys,eq] using cy)
        · have eq : f y = a := by simpa [c,ys] using cy
          exact avoid y ys x xy.symm (by simpa [c,xs,eq] using cx)
        · exact pc x y a xy (by simpa [c,xs] using cx) (by simpa [c,ys] using cy)
      · intro x hx
        have no : x ∉ S := fun hs => hx (mem_filter.mp hs).1
        simpa [c,no] using off x hx
      · intro x xT
        by_cases xs : x ∈ S
        · have eq := (mem_filter.mp xs).2
          simp [c,xs,eq]
        · have ne : (layer x).val ≠ n := fun h => xs (mem_filter.mpr ⟨xT,h⟩)
          rw [show c x = p x by simp [c,xs],state x xT]
          omega
      · intro x xT a hit
        by_cases xs : x ∈ S
        · have eq : f x = a := by simpa [c,xs] using hit
          exact eq ▸ (mem_inter.mp (member x xs)).1
        · exact written x xT a (by simpa [c,xs] using hit)
      · intro t
        let H := S.filter (fun x => G.Adj t x ∧ some (f x) = edgeColorAt G e t x)
        have sub : incoming G e c t ⊆ incoming G e p t ∪ H := by
          intro x hx
          obtain ⟨near,matchColor⟩ := mem_filter.mp hx
          by_cases xs : x ∈ S
          · exact mem_union_right _ (mem_filter.mpr ⟨xs,(G.mem_neighborFinset ..).mp near,
              by simpa [c,xs] using matchColor⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨near,by simpa [c,xs] using matchColor⟩)
        have bound := (card_le_card sub).trans (card_union_le ..)
        have oneHit : H.card ≤ 1 := one t
        have prior := load t
        omega
  obtain ⟨p,pc,off,state,written,load⟩ := build m
  refine ⟨p,?_,pc,off,?_,load⟩
  · intro x a hit
    have no : x ∉ T := fun hx => by simp [blank x hx] at hit
    exact (off x no).trans hit
  · intro x hx
    cases h : p x with
    | some a => exact ⟨a,written x hx a h,rfl⟩
    | none => exact ((Nat.not_le_of_lt (layer x).isLt) ((state x hx).mp h)).elim
theorem color_from_internal_slack (q : ℕ) (hq : 0 < q) (d : ℕ) (hd : 8*q ≤ d)
    (e : G.edgeSet → C) (degree : ∀ x, G.degree x ≤ d)
    (edge : ∀ a b : G.edgeSet, a ≠ b → (∃ t, t ∈ (a:Sym2 V) ∧ t ∈ (b:Sym2 V)) → e a ≠ e b)
    (old : V → Option C) (proper : ProperPartial G old) (T : Finset V) (blank : ∀ x ∈ T, old x = none)
    (L : V → Finset C) (fresh : ∀ x ∈ T, ∀ a ∈ L x, ∀ y, G.Adj x y → old y ≠ some a)
    (room : ∀ x ∈ T, (T.filter (G.Adj x)).card + d/q ≤ (L x).card) :
    ∃ c : V → Option C, Extends c old ∧ ProperPartial G c ∧
      (∀ x ∉ T, c x = old x) ∧ (∀ x ∈ T, ∃ a ∈ L x, c x = some a) ∧
      ∀ t, (incoming G e c t).card ≤ (incoming G e old t).card + 2^(8*(8*q)+8) := by
  apply color_selected G q hq d hd e degree edge old proper T blank L fresh
  intro x hx
  refine ⟨L x,fun _ h => h,?_⟩
  apply le_trans _ (room x hx)
  apply Nat.add_le_add_right
  exact card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
end MolloyReed.ExceptionalSlack
end
section
namespace MolloyReed.FailureSetExtension
open Finset SparseBatches SeparatedCliqueExtension ThinBoundaryFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d : ℕ}
noncomputable def failures (δ : ℝ) (core : V → Option (Fin (d+1))) :=
  univ.filter (fun v => core v=none ∧ ¬Routes G δ core v)
end MolloyReed.FailureSetExtension
end
section
namespace MolloyReed.NearPalettePruning
open Finset
open scoped Classical
private theorem many_le {X : Type*} (S : Finset X) (w : X → ℕ) {h : ℕ}
    (small : ∑ x ∈ S,w x ≤ h*h) : (S.filter (fun x => h<w x)).card ≤ h := by
  let A := S.filter (fun x => h<w x)
  have pay : (h+1)*A.card ≤ ∑ x ∈ S,w x := calc
    _ = ∑ _x ∈ A,(h+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ A,w x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  by_contra! no
  change h<A.card at no
  nlinarith only [small,pay,no]
theorem trim_reserving {X C : Type*} [DecidableEq X] [DecidableEq C] (X₀ : Finset X) (P : Finset C)
    (L : X → Finset C) (h reserved : ℕ) (fits : X₀.card+reserved≤P.card) (room : h+reserved≤P.card)
    (mass : ∑ x ∈ X₀,(P \ L x).card ≤ h*h) :
    ∃ B ⊆ X₀, ∃ K ⊆ P, X₀.card ≤ B.card+h ∧ P.card ≤ K.card+h ∧ B.card+reserved≤K.card ∧
      (∀ x∈B,(K \ L x).card≤h) ∧ (∀ a∈K,(B.filter (fun x => a∉L x)).card≤h) := by
  let column (a : C) := (X₀.filter (fun x => a∉L x)).card
  have count : ∑ a ∈ P,column a = ∑ x ∈ X₀,(P \ L x).card := by
    change ∑ a ∈ P,(X₀.filter (fun x => a∉L x)).card = _
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← card_filter]
    exact congrArg card (by ext a; simp)
  let K := P.filter (fun a => column a ≤ h)
  let good := X₀.filter (fun x => (P \ L x).card ≤ h)
  have ksub : K ⊆ P := filter_subset ..
  have rsub : good ⊆ X₀ := filter_subset ..
  have cb := many_le P column (count.trans_le mass)
  have rb := many_le X₀ (fun x => (P \ L x).card) mass
  have cols : P.card≤K.card+h := by
    have split := card_filter_add_card_filter_not (s:=P) (p:=fun a => column a≤h)
    simp only [not_le] at split
    change _≤(P.filter _).card+h
    omega
  have rows : X₀.card≤good.card+h := by
    have split := card_filter_add_card_filter_not (s:=X₀) (p:=fun x => (P \ L x).card≤h)
    simp only [not_le] at split
    change _≤(X₀.filter _).card+h
    omega
  obtain ⟨B,small,size⟩ := exists_subset_card_eq (s:=good) (min_le_left good.card (K.card-reserved))
  refine ⟨B,small.trans rsub,K,ksub,?_,cols,by omega,?_,?_⟩
  · omega
  · intro x hx
    apply (card_le_card (show K \ L x ⊆ P \ L x from fun a ha =>
      mem_sdiff.mpr ⟨ksub (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩)).trans
    exact (mem_filter.mp (small hx)).2
  · intro a ha
    apply (card_le_card (filter_subset_filter _ (small.trans rsub))).trans
    exact (mem_filter.mp ha).2
end MolloyReed.NearPalettePruning
end
section
namespace MolloyReed.ResidualReuseGeometry
open Finset SafePairRound SparseBatches CoreBoundaryLimits
open MixedExtensionFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} (c : V → Option (Fin k))
def neighbors (Z : Finset V) (v : V) := G.neighborFinset v ∩ Z
noncomputable def pairs (Z : Finset V) (v : V) := (nonedges G v).filter (· ⊆ Z)
variable {d : ℕ}
end MolloyReed.ResidualReuseGeometry
end
section
namespace MolloyReed.ProfileCliqueFinish
open Finset SparseBatches CoreBoundaryLimits
open scoped Classical
universe u
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {C : Type} [Fintype C] [DecidableEq C] {I : Type u}
theorem blank_neighbors_succ_le {d : ℕ} (p : V → Option (Fin (d+1))) (v : V) (degree : G.degree v≤d) :
    (CoreBoundaryLimits.blank G p v).card+1 ≤ (available G p v).card := by
  have used := used_le_colored G p v
  have split := card_sdiff_add_card_eq_card (show CoreBoundaryLimits.blank G p v ⊆ G.neighborFinset v from filter_subset ..)
  change (colored G p v).card + (CoreBoundaryLimits.blank G p v).card = _ at split
  rw [G.card_neighborFinset_eq_degree] at split
  rw [list_size]
  omega
end MolloyReed.ProfileCliqueFinish
end
section
namespace MolloyReed.NearPaletteBoundary
open Finset ResidualReuseGeometry SparseBatches CoreBoundaryLimits
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private theorem pair_at {v x y : V} (S : Finset V) (ne : x≠y) :
    ({x,y} : Finset V)∈pairs G S v ↔ x∈neighbors G S v ∧ y∈neighbors G S v ∧ ¬G.Adj x y := by
  simp only [pairs,mem_filter,DenseSparseCoverage.pair_mem G ne,insert_subset_iff,singleton_subset_iff,
    neighbors,mem_inter]
  tauto
theorem deficit (S : Finset V) (v : V) :
    let N := neighbors G S v
    DenseGeometry.deficit G N = N.card + 2*(pairs G S v).card := by
  classical
  intro N
  let E := pairs G S v
  let inc (x : V) (p : Finset V) : Prop := x∈p
  have above (x : V) (hx : x∈N) :
      (N \ G.neighborFinset x).card = 1+(E.bipartiteAbove inc x).card := by
    let R := N \ G.neighborFinset x
    have self : x∈R := mem_sdiff.mpr ⟨hx,by simp⟩
    have count : (R.erase x).card = (E.bipartiteAbove inc x).card := by
      apply card_bij (fun y _ => ({x,y} : Finset V))
      · intro y hy
        obtain ⟨ne,inside⟩ := mem_erase.mp hy
        obtain ⟨yn,off⟩ := mem_sdiff.mp inside
        exact (mem_bipartiteAbove _).mpr ⟨(pair_at G S ne.symm).mpr
          ⟨hx,yn,fun h => off ((G.mem_neighborFinset ..).mpr h)⟩,by simp [inc]⟩
      · intro y hy z _ he
        have h : y∈({x,z} : Finset V) := he ▸ (by simp : y∈({x,y} : Finset V))
        exact (by simpa using h : y=x ∨ y=z).resolve_left (mem_erase.mp hy).1
      · intro p hp
        obtain ⟨inE,contains⟩ := (mem_bipartiteAbove _).mp hp
        have raw := (mem_filter.mp inE).1
        obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp raw).1).2
        rcases (by simpa [inc] using contains : x=a ∨ x=b) with rfl|rfl
        · obtain ⟨_,hb,off⟩ := (pair_at G S ab).mp inE
          exact ⟨b,mem_erase.mpr ⟨ab.symm,mem_sdiff.mpr ⟨hb,
            fun h => off ((G.mem_neighborFinset ..).mp h)⟩⟩,rfl⟩
        · obtain ⟨ha,_,off⟩ := (pair_at G S ab).mp inE
          exact ⟨a,mem_erase.mpr ⟨ab,mem_sdiff.mpr ⟨ha,
            fun h => off ((G.mem_neighborFinset ..).mp h).symm⟩⟩,pair_comm ..⟩
    have del := card_erase_add_one self
    change R.card=_
    omega
  have below (p : Finset V) (hp : p∈E) : (N.bipartiteBelow inc p).card=2 := by
    obtain ⟨hn,hs⟩ := mem_filter.mp hp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hn).1
    have eq : N.bipartiteBelow inc p=p := by
      ext x
      exact ⟨fun h => ((mem_bipartiteBelow _).mp h).2,
        fun h => (mem_bipartiteBelow _).mpr ⟨mem_inter.mpr ⟨sub h,hs h⟩,h⟩⟩
    rwa [eq]
  calc
    _ = ∑ x ∈ N,(1+(E.bipartiteAbove inc x).card) := sum_congr rfl above
    _ = N.card + ∑ p ∈ E,(N.bipartiteBelow inc p).card := by
      rw [sum_add_distrib,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]; simp
    _ = N.card + ∑ _p ∈ E,2 := congrArg _ (sum_congr rfl below)
    _ = _ := by simp [E,mul_comm]
end MolloyReed.NearPaletteBoundary
end
section
namespace MolloyReed.FailurePacking
open Finset SparseBatches CoreBoundaryLimits ResidualReuseGeometry MixedExtensionFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
def Block (c : V → Option (Fin (d+1))) (T : Finset V) (floor h boundary : ℕ) : Prop :=
  T.Nonempty ∧ ∃ K : Finset (Fin (d+1)), T.card≤K.card ∧ floor≤K.card+h ∧
    (∀ x∈T,(K \ available G c x).card≤h) ∧
    (∀ a∈K,(T.filter (fun x => a∉available G c x)).card≤h) ∧
    ∀ x∈T,(blank G c x \ T).card≤boundary
private theorem trim {X : Type} [DecidableEq X] (S : Finset X) (w : X → ℕ) (h : ℕ)
    (budget : ∑ x∈S,w x ≤ h*h) :
    S.card ≤ (S.filter (fun x => w x≤h)).card+h := by
  let A := S.filter (fun x => h<w x)
  have pay : (h+1)*A.card ≤ h*h := calc
    _ = ∑ _x∈A,(h+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈A,w x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x∈S,w x := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := budget
  have cap : A.card≤h := by
    by_contra! no
    have bill := Nat.mul_le_mul_left h no
    nlinarith
  have split := card_filter_add_card_filter_not (s:=S) (p:=fun x => w x≤h)
  simp only [not_le] at split
  change (S.filter (fun x => h<w x)).card≤h at cap
  omega
private theorem pair_common {C : Type} [DecidableEq C] (P X Y : Finset C) :
    P.card≤(X∩Y).card + (P\X).card + (P\Y).card := by
  have sub : P ⊆ X∩Y ∪ ((P\X) ∪ (P\Y)) := by intro a ha; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have total := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  omega
private theorem missing (c : V → Option (Fin (d+1))) (Y : Finset V) (v : V)
    (empty : ∀ x∈Y,c x=none) (P : Finset (Fin (d+1))) (h : ℕ)
    (close : ∀ x∈Y,(P \ available G c x).card≤2*h) :
    (P.card-4*h)*(pairs G Y v).card ≤ BlankPairWitness.mass G (BlankPairFinish.legal G c) v := by
  let F := pairs G Y v
  let cnt (p : Finset V) := (univ.filter (fun a : Fin (d+1) => ∀ x∈p,BlankPairFinish.legal G c x a)).card
  have pairBound (p : Finset V) (hp : p∈F) : P.card-4*h≤cnt p := by
    have sub : p ⊆ Y := (mem_filter.mp hp).2
    have two : p.card=2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    have xY := sub (show x∈({x,y}:Finset V) by simp)
    have yY := sub (show y∈({x,y}:Finset V) by simp)
    have eq : cnt {x,y} = (available G c x ∩ available G c y).card := by
      unfold cnt
      congr 1
      ext a
      simp [BlankPairFinish.legal,empty x xY,empty y yY,mem_list]
    rw [eq]
    have xsmall := close x xY
    have ysmall := close y yY
    have common := pair_common P (available G c x) (available G c y)
    omega
  calc
    _ = ∑ _p∈F,(P.card-4*h) := by simp [F,mul_comm]
    _ ≤ ∑ p∈F,cnt p := sum_le_sum pairBound
    _ ≤ _ := by
      rw [BlankPairWitness.mass_eq_common_lists]
      exact sum_le_sum_of_subset (filter_subset ..)
theorem local_block (c : V → Option (Fin (d+1))) (S : Finset V) (v : V) (hv : v∈S)
    (empty : ∀ x∈S,c x=none) (degree : ∀ x,G.degree x≤d)
    (n g h s : ℕ) (floor : n≤(available G c v).card) (room : 4*h<n) (gsmall : g≤h)
    (nearMin : ∀ x∈S,(available G c v).card≤(available G c x).card+g)
    (tight : (available G c v).card≤(neighbors G S v).card+s)
    (mix : MixedExtensionWitness.mass (opportunity G c v)+(d+1)*g≤h*h)
    (pair : (d+1)*(n-4*h)+2*BlankPairWitness.mass G (BlankPairFinish.legal G c) v ≤ h*h*(n-4*h)) :
    ∃ T ⊆ S, v∈T ∧ Block G c T n h (s+5*h) := by
  classical
  let N := neighbors G S v
  let P := available G c v
  let gain (x : V) := (available G c x \ P).card
  let loss (x : V) := (P \ available G c x).card
  have nDeg : N.card≤d+1 := (card_le_card (inter_subset_left : N ⊆ G.neighborFinset v)).trans
    ((G.card_neighborFinset_eq_degree v).le.trans ((degree v).trans (Nat.le_succ d)))
  have subBlank : N ⊆ blank G c v := fun x hx => mem_filter.mpr ⟨(mem_inter.mp hx).1,empty _ (mem_inter.mp hx).2⟩
  have gains : ∑ x∈N,gain x ≤ MixedExtensionWitness.mass (opportunity G c v) := by
    rw [mixed_mass]
    exact sum_le_sum_of_subset subBlank
  have diff (x : V) (hx : x∈N) : loss x ≤ gain x+g := by
    have cmp := nearMin x (mem_inter.mp hx).2
    have a := card_sdiff_add_card_inter P (available G c x)
    have b := card_sdiff_add_card_inter (available G c x) P
    rw [inter_comm (available G c x)] at b
    change P.card≤ _+g at cmp
    dsimp only [loss,gain]
    omega
  have losses : ∑ x∈N,loss x ≤ h*h := calc
    _ ≤ ∑ x∈N,(gain x+g) := sum_le_sum diff
    _ = (∑ x∈N,gain x)+N.card*g := by simp [sum_add_distrib]
    _ ≤ _ := (Nat.add_le_add gains (Nat.mul_le_mul_right _ nDeg)).trans mix
  let Y := N.filter (fun x => gain x≤h)
  have yN : Y ⊆ N := filter_subset ..
  have trim₁ : N.card≤Y.card+h := trim N gain h (by omega)
  have both (x : V) (hx : x∈Y) : loss x≤2*h := by
    have a := diff x (yN hx)
    have b := (mem_filter.mp hx).2
    omega
  have ym := missing G c Y v (fun x hx => empty x (mem_inter.mp (yN hx)).2) P h both
  have pairBound := (Nat.mul_le_mul_right (pairs G Y v).card (Nat.sub_le_sub_right floor (4*h))).trans ym
  have ydeg : Y.card≤d+1 := (card_le_card yN).trans nDeg
  have nearY : neighbors G Y v=Y := inter_eq_right.mpr (yN.trans inter_subset_left)
  have incident := NearPaletteBoundary.deficit G Y v
  dsimp only at incident
  rw [nearY] at incident
  let missed (x : V) := (Y \ G.neighborFinset x).card
  have misses : ∑ x∈Y,missed x ≤ h*h := by
    change (∑ x∈Y,missed x) = Y.card+2*(pairs G Y v).card at incident
    have bound := Nat.mul_le_mul_right (n-4*h) ydeg
    apply Nat.le_of_mul_le_mul_right (c := n-4*h) _ (by omega)
    rw [incident]
    nlinarith only [bound,pairBound,pair]
  let Z := Y.filter (fun x => missed x≤h)
  have zY : Z ⊆ Y := filter_subset ..
  have trim₂ : Y.card≤Z.card+h := trim Y missed h misses
  have zN := zY.trans yN
  have feasible : Z.card+1≤P.card := (Nat.add_le_add_right (card_le_card (zN.trans subBlank)) 1).trans
    (ProfileCliqueFinish.blank_neighbors_succ_le G c v (degree v))
  have floor' : n≤P.card := floor
  obtain ⟨B,bz,K,kP,trim₃,kw,slots,rows,cols⟩ := NearPalettePruning.trim_reserving Z P (available G c) h 1
    feasible (by omega) ((sum_le_sum_of_subset zN).trans losses)
  let T := insert v B
  have bN := bz.trans zN
  have outside : v∉B := fun inB => G.loopless.irrefl v ((G.mem_neighborFinset ..).mp (mem_inter.mp (bN inB)).1)
  have memT : v∈T := mem_insert_self ..
  have del : N.card≤B.card+3*h := by omega
  refine ⟨T,insert_subset hv (bN.trans inter_subset_right),memT,⟨⟨v,memT⟩,K,?_,by omega,?_,?_,?_⟩⟩
  · simpa [T,card_insert_of_notMem outside] using slots
  · intro x hx
    rcases mem_insert.mp hx with heq|b
    · subst x
      change (K \ P).card≤h
      simp [sdiff_eq_empty_iff_subset.mpr kP]
    · exact rows x b
  · intro a ha
    have yes : a∈available G c v := kP ha
    simpa [T,filter_insert,yes] using cols a ha
  · intro x hx
    have bn : ∀ y∈B,c y=none := fun y hy => empty y (mem_inter.mp (bN hy)).2
    have inside : B∩G.neighborFinset x ⊆ blank G c x ∩ T := fun y hy => mem_inter.mpr
      ⟨mem_filter.mpr ⟨(mem_inter.mp hy).2,bn y (mem_inter.mp hy).1⟩,mem_insert_of_mem (mem_inter.mp hy).1⟩
    have near := card_le_card inside
    have q := card_sdiff_add_card_inter (blank G c x) T
    have list := ProfileCliqueFinish.blank_neighbors_succ_le G c x (degree x)
    rcases mem_insert.mp hx with heq|bx
    · subst x
      have eq : B∩G.neighborFinset v=B := inter_eq_left.mpr (bN.trans inter_subset_left)
      rw [eq] at near
      change (available G c v).card≤N.card+s at tight
      omega
    · have bY := bz.trans zY
      have m := (mem_filter.mp (bz bx)).2
      have missingB : (B\G.neighborFinset x).card≤h := (card_le_card
        (show B\G.neighborFinset x ⊆ Y\G.neighborFinset x from
          fun y hy => mem_sdiff.mpr ⟨bY (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩)).trans m
      have goodGain := (mem_filter.mp (bY bx)).2
      have a := card_sdiff_add_card_inter (available G c x) P
      have b := card_le_card (inter_subset_right : available G c x ∩ P ⊆ P)
      have cap := card_sdiff_add_card_inter B (G.neighborFinset x)
      change (available G c x \ P).card≤h at goodGain
      change P.card≤N.card+s at tight
      omega
end MolloyReed.FailurePacking
end
section
namespace MolloyReed.FailurePacking
open Finset SparseBatches CoreBoundaryLimits ResidualReuseGeometry MixedExtensionFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
def tag (c : V → Option (Fin (d+1))) (g : ℕ) (x : V) := (available G c x).card/g
structure Partition (c : V → Option (Fin (d+1))) (S : Finset V) (n g h s : ℕ) where
  slack : Finset V
  blocks : Finset (Finset V)
  slack_sub : slack ⊆ S
  block_sub : ∀ T∈blocks,T ⊆ S
  covers : ∀ x∈S,x∈slack ∨ ∃ T∈blocks,x∈T
  apart : ∀ T∈blocks,Disjoint slack T
  separate : ∀ T∈blocks,∀ D∈blocks,T≠D → Disjoint T D
  good : ∀ T∈blocks,Block G c T n h (s+5*h)
  room : ∀ x∈slack,(neighbors G (slack.filter (fun y => tag G c g x≤tag G c g y)) x).card+s≤(available G c x).card
omit [Fintype V] in
private theorem smaller {S T : Finset V} {v : V} (inS : v∈S) (removed : v∈T) : S\T ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq => (mem_sdiff.mp (show v∈S\T from eq.symm ▸ inS)).2 removed⟩
private theorem approx {k j g : ℕ} (gp : 0<g) (before : k/g≤j/g) : k≤j+g := by
  have above := Nat.lt_mul_div_succ k gp
  rw [Nat.mul_add,Nat.mul_one,mul_comm g (k/g)] at above
  have low := Nat.mul_le_mul_right g before
  have bound := Nat.div_mul_le_self j g
  omega
theorem pack (c : V → Option (Fin (d+1))) (F : Finset V) (deg : ∀ x,G.degree x≤d)
    (blankAt : ∀ x∈F,c x=none) (n g h s : ℕ) (gp : 0<g) (gs : g≤h) (hs : 4*h<n)
    (floorSize : ∀ x∈F,n≤(available G c x).card)
    (mixed : ∀ x∈F,MixedExtensionWitness.mass (opportunity G c x)+(d+1)*g≤h*h)
    (paired : ∀ x∈F,(d+1)*(n-4*h)+2*BlankPairWitness.mass G (BlankPairFinish.legal G c) x≤h*h*(n-4*h)) :
    Nonempty (Partition G c F n g h s) := by
  classical
  let rank := tag G c g
  have recurse (S : Finset V) : S ⊆ F → Nonempty (Partition G c S n g h s) := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro sub
    by_cases zero : S=∅
    · subst S
      exact ⟨⟨∅,∅,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
    obtain ⟨a,ha,min⟩ := exists_min_image S rank (nonempty_iff_ne_empty.mpr zero)
    let L (x : V) := available G c x
    let H := S.filter (fun x => rank x=rank a)
    have hS : H ⊆ S := filter_subset ..
    have aH : a∈H := mem_filter.mpr ⟨ha,rfl⟩
    by_cases found : ∃ v∈H,(L v).card < (neighbors G S v).card+s
    · obtain ⟨v,vH,tight⟩ := found
      have vS := hS vH
      have vF := sub vS
      have minimum (x : V) (hx : x∈S) : (L v).card≤(L x).card+g := by
        apply approx gp
        exact ((mem_filter.mp vH).2.le.trans (min x hx) : rank v≤rank x)
      obtain ⟨T,ts,vt,good⟩ := local_block G c S v vS (fun x hx => blankAt x (sub hx)) deg n g h s
        (floorSize v vF) hs gs minimum tight.le (mixed v vF) (paired v vF)
      obtain ⟨p⟩ := ih (S\T) (smaller vS vt) (sdiff_subset.trans sub)
      have outside (D : Finset V) (hd : D∈p.blocks) : Disjoint T D :=
        disjoint_left.mpr (fun x ht hu => (mem_sdiff.mp (p.block_sub D hd hu)).2 ht)
      refine ⟨⟨p.slack,insert T p.blocks,p.slack_sub.trans sdiff_subset,?_,?_,?_,?_,?_,p.room⟩⟩
      · intro D hd
        rcases mem_insert.mp hd with rfl|prior
        · exact ts
        · exact (p.block_sub _ prior).trans sdiff_subset
      · intro x hx
        by_cases inside : x∈T
        · exact Or.inr ⟨T,mem_insert_self ..,inside⟩
        · rcases p.covers x (mem_sdiff.mpr ⟨hx,inside⟩) with slack|⟨D,hd,xd⟩
          · exact Or.inl slack
          · exact Or.inr ⟨D,mem_insert_of_mem hd,xd⟩
      · intro D hd
        rcases mem_insert.mp hd with rfl|old
        · exact disjoint_left.mpr (fun x xA xT => (mem_sdiff.mp (p.slack_sub xA)).2 xT)
        · exact p.apart _ old
      · intro C hC D hD diff
        rcases mem_insert.mp hC with rfl|cP
        · exact outside D ((mem_insert.mp hD).resolve_left diff.symm)
        · rcases mem_insert.mp hD with rfl|dP
          · exact (outside C cP).symm
          · exact p.separate _ cP _ dP diff
      · intro D hD
        rcases mem_insert.mp hD with rfl|dP
        · exact good
        · exact p.good _ dP
    · obtain ⟨p⟩ := ih (S\H) (smaller ha aH) (sdiff_subset.trans sub)
      have inside : H ∪ p.slack ⊆ S := union_subset hS (p.slack_sub.trans sdiff_subset)
      refine ⟨⟨H ∪ p.slack,p.blocks,inside,fun D hd => (p.block_sub D hd).trans sdiff_subset,?_,?_,p.separate,p.good,?_⟩⟩
      · intro x hx
        by_cases inH : x∈H
        · exact Or.inl (mem_union_left _ inH)
        · rcases p.covers x (mem_sdiff.mpr ⟨hx,inH⟩) with slack|block
          · exact Or.inl (mem_union_right _ slack)
          · exact Or.inr block
      · intro D hd
        apply disjoint_left.mpr
        intro x hx xd
        rcases mem_union.mp hx with xH|xA
        · exact (mem_sdiff.mp (p.block_sub _ hd xd)).2 xH
        · exact disjoint_left.mp (p.apart _ hd) xA xd
      · intro x hx
        rcases mem_union.mp hx with xH|xA
        · have enough : (neighbors G S x).card+s≤(L x).card := le_of_not_gt (fun h => found ⟨x,xH,h⟩)
          exact (Nat.add_le_add_right (card_le_card (inter_subset_inter_left ((filter_subset ..).trans inside))) _).trans enough
        · have mem := mem_sdiff.mp (p.slack_sub xA)
          have later : rank a<rank x := lt_of_le_of_ne (min x mem.1) (fun eq => mem.2 (mem_filter.mpr ⟨mem.1,eq.symm⟩))
          apply le_trans _ (p.room x xA)
          apply Nat.add_le_add_right
          apply card_le_card
          apply inter_subset_inter_left
          intro y hy
          obtain ⟨ys,order⟩ := mem_filter.mp hy
          refine mem_filter.mpr ⟨?_,order⟩
          rcases mem_union.mp ys with yH|yA
          · have first : rank y=rank a := (mem_filter.mp yH).2
            change rank x≤rank y at order
            omega
          · exact yA
  exact recurse F (Subset.rfl)
end MolloyReed.FailurePacking
end
section
namespace MolloyReed.NearCliqueMatching
open Finset SparseBatches IndependentExtension ThinBoundaryFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
abbrev Row (V : Type) (d : ℕ) := Fin (d+1) × V × V
def ends (z : Row V d) : Finset V := {z.2.1,z.2.2}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
def hit (x : V) (a : Fin (d+1)) : Finset V :=
  (G.neighborFinset x).filter (fun t => edgeColorAt G e x t=some a)
def receivers (z : Row V d) := hit G e z.2.1 z.1 ∪ hit G e z.2.2 z.1
def Compatible (z w : Row V d) : Prop :=
  z.1≠w.1 ∧ Disjoint (ends z) (ends w) ∧ Disjoint (receivers G e z) (receivers G e w)
def Feasible (B : Finset V) (old : V → Option (Fin (d+1))) (P : Finset (Row V d)) : Prop :=
  (∀ z∈P, ends z ⊆ B ∧ z.2.1≠z.2.2 ∧ ¬G.Adj z.2.1 z.2.2 ∧
    ∀ x∈ends z, z.1∈available G old x) ∧
  ∀ z∈P, ∀ w∈P, z≠w → Compatible G e z w
omit [DecidableEq V] in
theorem hit_size (edge : EdgeProper G e) (x : V) (a : Fin (d+1)) : (hit G e x a).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht w hw
  exact unique_neighbor_of_edge_color G e edge x t w a
    ((G.mem_neighborFinset ..).mp (mem_filter.mp ht).1) ((G.mem_neighborFinset ..).mp (mem_filter.mp hw).1)
    (mem_filter.mp ht).2 (mem_filter.mp hw).2
end MolloyReed.NearCliqueMatching
end
section
namespace MolloyReed.FailurePackingPairLayers
open Finset IndependentExtension NearCliqueMatching ThinBoundaryFinish
open scoped Classical
variable {V U J : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype J] [DecidableEq J] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
theorem layer (edge : EdgeProper G e) (l r : U → V) (rel : U → U → Prop) [DecidableRel rel]
    (flip : ∀u v,rel u v → rel v u) (L : U → Finset (Fin (d+1)))
    (b k : ℕ) (pos : 0<b+2*k) (width : ∀ u,4*(b+2*k) ≤ (L u).card)
    (blockSize : ∀ u,(univ.filter (fun v => rel u v)).card≤b)
    (degree : ∀ t,(univ.filter (fun u => G.Adj (l u) t)).card+
      (univ.filter (fun u => G.Adj (r u) t)).card≤k) :
    ∃ f : U → Fin (d+1), (∀ u,f u∈L u) ∧
      (∀ u v, rel u v → f u=f v → u=v) ∧
      ∀ u v,u≠v → Disjoint (receivers G e (f u,l u,r u)) (receivers G e (f v,l v,r v)) := by
  classical
  let row (u : U) (a : Fin (d+1)) : Row V d := (a,l u,r u)
  let T (u : U) (a : Fin (d+1)) := receivers G e (row u a)
  let N (E : U → V) (t : V) := univ.filter (fun u => G.Adj (E u) t)
  let E (side : U → V) (t : V) := (N side t).image (fun u => (u,(edgeColorAt G e (side u) t).getD 0))
  let table (t : V) := E l t ∪ E r t
  have member {side : U → V} {u : U} {a : Fin (d+1)} {t : V} (h : t∈hit G e (side u) a) :
      (u,a)∈E side t := by
    obtain ⟨near,label⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp near⟩,
      by simp [label]⟩
  have read {u : U} {a : Fin (d+1)} {t : V} (h : t∈T u a) : (u,a)∈table t := by
    rcases mem_union.mp h with left|right
    · exact mem_union_left _ (member left)
    · exact mem_union_right _ (member right)
  have size (t : V) : (table t).card≤k :=
    (card_union_le ..).trans ((Nat.add_le_add (card_image_le (s:=N l t) (f:=_))
      (card_image_le (s:=N r t) (f:=_))).trans (degree t))
  let bad (u : U) (a : Fin (d+1)) := univ.filter (fun z : U × Fin (d+1) => z.1≠u ∧
    ((rel u z.1 ∧ z.2=a) ∨ ∃ t, t∈T u a ∧ t∈T z.1 z.2))
  have cap (u : U) (a : Fin (d+1)) : (bad u a).card≤b+2*k := by
    let mono := (univ.filter (fun v => rel u v)).image (fun v => (v,a))
    have cover : bad u a ⊆ mono ∪ (T u a).biUnion table := by
      intro z hz
      rcases (mem_filter.mp hz).2.2 with ⟨same,eq⟩|⟨t,ta,tb⟩
      · exact mem_union_left _ (mem_image.mpr ⟨z.1,mem_filter.mpr ⟨mem_univ _,same⟩,Prod.ext rfl eq.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t,ta,read tb⟩)
    have slots : (T u a).card≤2 := (card_union_le ..).trans (Nat.add_le_add
      (hit_size G e edge (l u) a) (hit_size G e edge (r u) a))
    have shared : ((T u a).biUnion table).card≤2*k := calc
      _ ≤ ∑ t∈T u a,(table t).card := card_biUnion_le
      _ ≤ ∑ _t∈T u a,k := sum_le_sum (fun t _ => size t)
      _ = (T u a).card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ slots
    exact (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans (blockSize u)) shared))
  obtain ⟨f,legal,avoid⟩ := ConflictTransversal.exists_selection L bad pos width (fun u a _ => cap u a)
    (fun _ _ _ inside => (mem_filter.mp inside).2.1)
    (by
      intro u a v b conf
      obtain ⟨ne,same|share⟩ := (mem_filter.mp conf).2
      · exact mem_filter.mpr ⟨mem_univ _,ne.symm,Or.inl ⟨flip _ _ same.1,same.2.symm⟩⟩
      · obtain ⟨t,tu,tv⟩ := share
        exact mem_filter.mpr ⟨mem_univ _,ne.symm,Or.inr ⟨t,tv,tu⟩⟩)
  refine ⟨f,legal,?_,?_⟩
  · intro u v groupEq colorEq
    by_contra diff
    exact avoid u v (mem_filter.mpr ⟨mem_univ _,Ne.symm diff,Or.inl ⟨groupEq,colorEq.symm⟩⟩)
  · intro u v diff
    exact disjoint_left.mpr (fun t hu hv => avoid u v
      (mem_filter.mpr ⟨mem_univ _,diff.symm,Or.inr ⟨t,hu,hv⟩⟩))
theorem schedule (edge : EdgeProper G e) (l r : U → V) (rel : U → U → Prop) [DecidableRel rel]
    (flip : ∀u v,rel u v → rel v u) (tag : U → J)
    (L : U → Finset (Fin (d+1))) (b k : ℕ) (pos : 0<b+2*k)
    (width : ∀ u,(univ.filter (rel u)).card+4*(b+2*k) ≤ (L u).card)
    (blockSize : ∀ u,(univ.filter (fun v => rel u v ∧ tag v=tag u)).card≤b)
    (degree : ∀ t j,(univ.filter (fun u => tag u=j ∧ G.Adj (l u) t)).card+
      (univ.filter (fun u => tag u=j ∧ G.Adj (r u) t)).card≤k) :
    ∃ f : U → Fin (d+1), (∀ u,f u∈L u) ∧ (∀ u v,rel u v → f u=f v → u=v) ∧
      ∀ t,(univ.filter (fun u => t∈receivers G e (f u,l u,r u))).card ≤ Fintype.card J := by
  classical
  let T (u : U) (c : Fin (d+1)) := receivers G e (c,l u,r u)
  have build (S : Finset J) : ∃ f : U → Fin (d+1), (∀ u,tag u∈S → f u∈L u) ∧
      (∀ u,tag u∈S → ∀ v,tag v∈S → rel u v → f u=f v → u=v) ∧
      ∀ u,tag u∈S → ∀ v,tag u=tag v → u≠v → Disjoint (T u (f u)) (T v (f v)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp,by simp⟩
    | @insert j S fresh ih =>
      obtain ⟨f,prev,unique,clear⟩ := ih
      let W := univ.filter (fun u => tag u=j)
      let used (u : U) := (univ.filter (fun v => rel u v ∧ tag v∈S)).image f
      let L' (u : W) := L u.val \ used u.val
      have wide (u : W) : 4*(b+2*k)≤(L' u).card := by
        have cost : (used u.val).card≤(univ.filter (rel u.val)).card := card_image_le.trans (card_le_card
          (show univ.filter (fun v => rel u.val v ∧ tag v∈S) ⊆ univ.filter (rel u.val)
            from fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩))
        have bound := card_sdiff_add_card_inter (L u.val) (used u.val)
        have cap := (card_le_card (inter_subset_right : L u.val ∩ used u.val ⊆ used u.val)).trans cost
        have orig := width u.val
        change 4*(b+2*k) ≤ (L u.val \ used u.val).card
        omega
      have liftSize (u : W) : (univ.filter (fun v : W => rel u.val v.val)).card≤b := by
        apply le_trans _ (blockSize u.val)
        exact card_le_card_of_injOn Subtype.val
          (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,
            (mem_filter.mp v.property).2.trans (mem_filter.mp u.property).2.symm⟩) Subtype.val_injective.injOn
      have liftDegree (t : V) (side : U → V) :
          (univ.filter (fun u : W => G.Adj (side u.val) t)).card ≤
            (univ.filter (fun u => tag u=j ∧ G.Adj (side u) t)).card :=
        card_le_card_of_injOn Subtype.val (fun u hu => mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp u.property).2,(mem_filter.mp hu).2⟩) Subtype.val_injective.injOn
      obtain ⟨g,allowed,distinct,clean⟩ := layer G e edge (fun u : W => l u.val)
        (fun u : W => r u.val) (fun u v => rel u.val v.val) (fun u v => flip u.val v.val) L' b k pos wide liftSize
        (fun t => (Nat.add_le_add (liftDegree t l) (liftDegree t r)).trans (degree t j))
      let next (u : U) := if hu : u∈W then g ⟨u,hu⟩ else f u
      have on (u : U) (h : tag u=j) : next u=g ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩ := by
        simp [next,W,h]
      have off (u : U) (h : tag u≠j) : next u=f u := by simp [next,W,h]
      have apart (u : U) (hu : tag u=j) (v : U) (hv : tag v∈S) (same : rel u v) :
          next u≠f v := by
        intro eq
        let z : W := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
        have h : g z=f v := (on u hu).symm.trans eq
        exact (mem_sdiff.mp (allowed z)).2 (mem_image.mpr
          ⟨v,mem_filter.mpr ⟨mem_univ _,same,hv⟩,h.symm⟩)
      refine ⟨next,?_,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with eq|old
        · rw [on u eq]
          exact (mem_sdiff.mp (allowed _)).1
        · rw [off u (fun h => fresh (h ▸ old))]
          exact prev u old
      · intro u hu v hv same eq
        by_cases ju : tag u=j
        · by_cases jv : tag v=j
          · exact congrArg Subtype.val (distinct ⟨u,mem_filter.mpr ⟨mem_univ _,ju⟩⟩
              ⟨v,mem_filter.mpr ⟨mem_univ _,jv⟩⟩ same
              ((on u ju).symm.trans (eq.trans (on v jv))))
          · exact False.elim (apart u ju v ((mem_insert.mp hv).resolve_left jv) same (eq.trans (off v jv)))
        · by_cases jv : tag v=j
          · exact False.elim (apart v jv u ((mem_insert.mp hu).resolve_left ju) (flip _ _ same) (eq.symm.trans (off u ju)))
          · exact unique _ ((mem_insert.mp hu).resolve_left ju) _ ((mem_insert.mp hv).resolve_left jv)
              same ((off u ju).symm.trans (eq.trans (off v jv)))
      · intro u hu v same diff
        by_cases ju : tag u=j
        · have jv := same.symm.trans ju
          rw [on u ju,on v jv]
          exact clean ⟨u,mem_filter.mpr ⟨mem_univ _,ju⟩⟩ ⟨v,mem_filter.mpr ⟨mem_univ _,jv⟩⟩
            (fun h => diff (congrArg Subtype.val h))
        · have jv : tag v≠j := fun h => ju (same.trans h)
          rw [off u ju,off v jv]
          exact clear _ ((mem_insert.mp hu).resolve_left ju) _ same diff
  obtain ⟨f,legal,distinct,clean⟩ := build univ
  refine ⟨f,fun u => legal u (mem_univ _),fun u v => distinct u (mem_univ _) v (mem_univ _),?_⟩
  intro t
  rw [← card_univ (α := J)]
  apply card_le_card_of_injOn tag (fun _ _ => mem_univ _)
  intro u hu v hv eq
  by_contra diff
  exact disjoint_left.mp (clean u (mem_univ _) v eq diff) (mem_filter.mp hu).2 (mem_filter.mp hv).2
end MolloyReed.FailurePackingPairLayers
end
section
namespace MolloyReed.FailurePackingPairLayers
open Finset IndependentExtension NearCliqueMatching ThinBoundaryFinish
open scoped Classical
variable {V U I J : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype J] [DecidableEq J] {d : ℕ}
theorem overlap (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (degree : ∀ t,G.degree t≤d) (Q : ℕ) (Qp : 0<Q) (large : Q≤d)
    (l r : U → V) (li : Function.Injective l) (ri : Function.Injective r)
    (rel : U → U → Prop) [DecidableRel rel] (flip : ∀u v,rel u v → rel v u)
    (chunk : U → J) (L : U → Finset (Fin (d+1))) (b : ℕ)
    (wide : ∀u,(univ.filter (rel u)).card+4*(b+4*(d/Q))≤(L u).card)
    (small : ∀u,(univ.filter (fun v => rel u v ∧ chunk v=chunk u)).card≤b) :
    ∃f : U → Fin (d+1), (∀u,f u∈L u) ∧ (∀u v,rel u v → f u=f v → u=v) ∧
      ∀t,(univ.filter (fun u => t∈receivers G e (f u,l u,r u))).card ≤
        Fintype.card J*(2^(8*Q+8))^2 := by
  classical
  let m := 2^(8*Q+8)
  obtain ⟨classes,bound⟩ := LocalPartition.exists_neighborhood_partition Qp G d large degree
  let tag (u : U) : J × Fin m × Fin m := (chunk u,classes (l u),classes (r u))
  have side (E : U → V) (inj : Function.Injective E) (t : V) (j : J × Fin m × Fin m)
      (i : Fin m) (read : ∀u,tag u=j → classes (E u)=i) :
      (univ.filter (fun u => tag u=j ∧ G.Adj (E u) t)).card≤d/Q := by
    apply le_trans _ (bound t i)
    apply card_le_card_of_injOn E _ inj.injOn
    intro u hu
    obtain ⟨same,adj⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj.symm,read _ same⟩
  have pos := Nat.div_pos large Qp
  obtain ⟨f,mem,unique,load⟩ := schedule G e edge l r rel flip tag L b (2*(d/Q)) (by omega)
    (fun u => by have h := wide u; omega) (fun u => (card_le_card
      (show univ.filter (fun v => rel u v ∧ tag v=tag u) ⊆ univ.filter (fun v => rel u v ∧ chunk v=chunk u)
        from fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1, congrArg Prod.fst (mem_filter.mp hv).2.2⟩)).trans (small u))
    (fun t j => by
      have l' := side l li t j j.2.1 (fun _ hj => congrArg (fun z : J × Fin m × Fin m => z.2.1) hj)
      have r' := side r ri t j j.2.2 (fun _ hj => congrArg (fun z : J × Fin m × Fin m => z.2.2) hj)
      omega)
  exact ⟨f,mem,unique,fun t => by simpa [m,pow_two] using load t⟩
theorem chunks [DecidableEq I] (owner : U → I) (D h : ℕ) (pos : 0<h)
    (cap : ∀i,(univ.filter (fun u => owner u=i)).card≤D) :
    ∃chunk : U → Fin (D/h+1), ∀u,(univ.filter
      (fun v => owner v=owner u ∧ chunk v=chunk u)).card ≤ h := by
  classical
  let fiber (i : I) := univ.filter (fun v => owner v=i)
  let index (i : I) (u : U) := if hu : u∈fiber i then ((Fintype.equivFin (fiber i)) ⟨u,hu⟩).val else 0
  have inside (u : U) : u∈fiber (owner u) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let idx (u : U) := index (owner u) u
  have below (u : U) : idx u<D := by
    dsimp [idx,index]
    rw [dif_pos (inside u)]
    exact lt_of_lt_of_le (Fin.isLt _) (by rw [Fintype.card_coe]; exact cap (owner u))
  let chunk (u : U) : Fin (D/h+1) := ⟨idx u/h,Nat.lt_succ_of_le (Nat.div_le_div_right (below u).le)⟩
  refine ⟨chunk,fun u => ?_⟩
  let modIndex (v : U) : Fin h := ⟨idx v%h,Nat.mod_lt _ pos⟩
  have le := card_le_card_of_injOn (s := univ.filter (fun v => owner v=owner u ∧ chunk v=chunk u))
    (t := (univ : Finset (Fin h))) modIndex (fun _ _ => mem_univ _) (by
      intro v hv w hw same
      obtain ⟨vo,vc⟩ := (mem_filter.mp hv).2
      obtain ⟨wo,wc⟩ := (mem_filter.mp hw).2
      have divs : idx v/h=idx w/h := congrArg Fin.val (vc.trans wc.symm)
      have mods : idx v%h=idx w%h := congrArg Fin.val same
      have eqn : idx v=idx w := by
        have a := Nat.div_add_mod (idx v) h
        have b := Nat.div_add_mod (idx w) h
        rw [divs,mods] at a
        omega
      change index (owner v) v = index (owner w) w at eqn
      rw [vo,wo] at eqn
      have vmem : v∈fiber (owner u) := mem_filter.mpr ⟨mem_univ _,vo⟩
      have wmem : w∈fiber (owner u) := mem_filter.mpr ⟨mem_univ _,wo⟩
      simp only [index,dif_pos vmem,dif_pos wmem] at eqn
      exact congrArg Subtype.val ((Fintype.equivFin (fiber (owner u))).injective (Fin.ext eqn)))
  simpa using le
end MolloyReed.FailurePackingPairLayers
end
section
namespace MolloyReed.NearCliqueMatching
open Finset SparseBatches IndependentExtension ThinBoundaryFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
omit [Fintype V] [DecidableEq V] in
private theorem edge_swap (x y : V) (near : G.Adj x y) :
    edgeColorAt G e x y=edgeColorAt G e y x := by
  simp only [edgeColorAt,dif_pos near,dif_pos near.symm]
  exact congrArg some (congrArg e (Subtype.ext Sym2.eq_swap))
theorem seen_pairs (B : Finset V) (old p : V → Option (Fin (d+1))) (P : Finset (Row V d))
    (ok : Feasible G e B old P) (written : ∀ z∈P,∀ x∈ends z,p x=some z.1) (N : Finset V) :
    P.card ≤ (PersistentReserve.repeated N p).card + (B \ N).card := by
  classical
  let S := P.filter (fun z => ends z ⊆ N)
  have visible : S.card ≤ (PersistentReserve.repeated N p).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨inP,seen⟩ := mem_filter.mp hz
      change z.1 ∈ PersistentReserve.repeated N p
      have l : z.2.1∈ends z := by simp [ends]
      have r : z.2.2∈ends z := by simp [ends]
      have both : ends z ⊆ N.filter (fun x => p x=some z.1) := fun x hx =>
        mem_filter.mpr ⟨seen hx,written z inP x hx⟩
      have size := card_le_card both
      exact mem_filter.mpr ⟨PersistentReserve.mem_used.mpr ⟨_,seen l,written z inP _ l⟩,
        by simpa [ends,(ok.1 z inP).2.1] using size⟩
    · intro z hz w hw eq
      by_contra diff
      exact (ok.2 z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 diff).1 eq
  have blind : (P \ S).card ≤ (B \ N).card := by
    let choose (z : Row V d) := if z.2.1 ∈ N then z.2.2 else z.2.1
    have endpoint (z : Row V d) : choose z∈ends z := by by_cases h : z.2.1∈N <;> simp [choose,h,ends]
    apply card_le_card_of_injOn choose
    · intro z hz
      obtain ⟨inP,miss⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨(ok.1 z inP).1 (endpoint z),?_⟩
      intro hin
      apply miss
      refine mem_filter.mpr ⟨inP,?_⟩
      by_cases first : z.2.1∈N
      · exact insert_subset first (singleton_subset_iff.mpr (by simpa [choose,first] using hin))
      · simp [choose,first] at hin
    · intro z hz w hw eq
      by_contra diff
      have apart := (ok.2 z (mem_sdiff.mp hz).1 w (mem_sdiff.mp hw).1 diff).2.1
      exact disjoint_left.mp apart (endpoint z) (eq ▸ endpoint w)
  have size := card_sdiff_add_card_eq_card (show S ⊆ P from filter_subset ..)
  omega
theorem realize (edge : EdgeProper G e) (B : Finset V) (old : V → Option (Fin (d+1)))
    (P : Finset (Row V d)) (ok : Feasible G e B old P) (proper : ProperPartial G old)
    (blank : ∀ x∈B,old x=none) :
    ∃ p, Extends p old ∧ ProperPartial G p ∧ (∀ x∉P.biUnion ends,p x=old x) ∧
      (∀ z∈P,∀ x∈ends z,p x=some z.1) ∧
      (∀ t,(incoming G e p t).card ≤ (incoming G e old t).card+1) ∧
      ∀ w, Extends w p → ∀ t, P.card ≤ (PersistentReserve.repeated (G.neighborFinset t) w).card +
        (B \ G.neighborFinset t).card := by
  classical
  let D := P.biUnion ends
  have existsRow (x : V) (hx : x∈D) : ∃ z∈P,x∈ends z := mem_biUnion.mp hx
  let p (x : V) := if hx : x∈D then some (existsRow x hx).choose.1 else old x
  have off (x : V) (hx : x∉D) : p x=old x := by simp [p,hx]
  have atRow (z : Row V d) (hz : z∈P) (x : V) (hx : x∈ends z) : p x=some z.1 := by
    have member : x∈D := mem_biUnion.mpr ⟨z,hz,hx⟩
    obtain ⟨zp,xe⟩ := (existsRow x member).choose_spec
    have unique : (existsRow x member).choose=z := by
      by_contra diff
      exact disjoint_left.mp (ok.2 _ zp _ hz diff).2.1 xe hx
    simp [p,member,unique]
  have keep : Extends p old := by
    intro x a prev
    by_cases inside : x∈D
    · obtain ⟨z,zp,hit⟩ := existsRow x inside
      have empty := blank x ((ok.1 z zp).1 hit)
      simp [empty] at prev
    · exact (off x inside).trans prev
  have pc : ProperPartial G p := by
    intro x y a adj hx hy
    by_cases xi : x∈D
    · obtain ⟨z,zp,xz⟩ := existsRow x xi
      have za := Option.some.inj ((atRow z zp x xz).symm.trans hx)
      by_cases yi : y∈D
      · obtain ⟨w,wp,yw⟩ := existsRow y yi
        have wa := Option.some.inj ((atRow w wp y yw).symm.trans hy)
        have eq : z=w := by
          by_contra ne
          exact (ok.2 _ zp _ wp ne).1 (za.trans wa.symm)
        subst w
        have no := (ok.1 z zp).2.2.1
        have xcases : x=z.2.1 ∨ x=z.2.2 := by simpa [ends] using xz
        have ycases : y=z.2.1 ∨ y=z.2.2 := by simpa [ends] using yw
        rcases xcases with rfl|rfl <;> rcases ycases with rfl|rfl
        · exact adj.ne rfl
        · exact no adj
        · exact no adj.symm
        · exact adj.ne rfl
      · exact (mem_filter.mp ((ok.1 z zp).2.2.2 x xz)).2 y adj
          ((off y yi).symm.trans (hy.trans (congrArg some za.symm)))
    · by_cases yi : y∈D
      · obtain ⟨w,wp,yw⟩ := existsRow y yi
        have wa := Option.some.inj ((atRow w wp y yw).symm.trans hy)
        exact (mem_filter.mp ((ok.1 w wp).2.2.2 y yw)).2 x adj.symm
          ((off x xi).symm.trans (hx.trans (congrArg some wa.symm)))
      · exact proper x y a adj ((off x xi).symm.trans hx) ((off y yi).symm.trans hy)
  have load (t : V) : (incoming G e p t).card ≤ (incoming G e old t).card+1 := by
    let hits := incoming G e p t ∩ D
    have inspect {x : V} (hx : x∈hits) : ∃ z∈P, x∈ends z ∧ t∈receivers G e z ∧
        edgeColorAt G e t x=some z.1 := by
      obtain ⟨hitx,xi⟩ := mem_inter.mp hx
      obtain ⟨near,match'⟩ := mem_filter.mp hitx
      have adj := (G.mem_neighborFinset ..).mp near
      obtain ⟨z,zp,xz⟩ := existsRow x xi
      have label := match'.symm.trans (atRow z zp x xz)
      have receiver : t∈hit G e x z.1 := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj.symm,
        (edge_swap G e x t adj.symm).trans label⟩
      refine ⟨z,zp,xz,?_,label⟩
      rcases (show x=z.2.1 ∨ x=z.2.2 by simpa [ends] using xz) with rfl|rfl
      · exact mem_union_left _ receiver
      · exact mem_union_right _ receiver
    have one : hits.card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨z,zp,_,zt,hz⟩ := inspect hx
      obtain ⟨w,wp,_,wt,hw⟩ := inspect hy
      have same : z=w := by
        by_contra ne
        exact disjoint_left.mp (ok.2 z zp w wp ne).2.2 zt wt
      subst w
      exact unique_neighbor_of_edge_color G e edge t x y z.1
        ((G.mem_neighborFinset ..).mp (mem_filter.mp (mem_inter.mp hx).1).1)
        ((G.mem_neighborFinset ..).mp (mem_filter.mp (mem_inter.mp hy).1).1) hz hw
    have sub : incoming G e p t ⊆ incoming G e old t ∪ hits := by
      intro x hx
      by_cases inside : x∈D
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,inside⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,(off x inside).symm.trans (mem_filter.mp hx).2⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left one _))
  exact ⟨p,keep,pc,off,atRow,load,fun w ext t => seen_pairs G e B old w P ok
    (fun z hz x hx => ext x z.1 (atRow z hz x hx)) (G.neighborFinset t)⟩
end MolloyReed.NearCliqueMatching
end
section
namespace MolloyReed.NearCliqueMatching
open Finset SparseBatches IndependentExtension ThinBoundaryFinish
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
theorem merge (old : V → Option (Fin (d+1))) (B : I → Finset V)
    (seed : I → V → Option (Fin (d+1))) (proper : ProperPartial G old)
    (apart : ∀ i j, i≠j → Disjoint (B i) (B j))
    (crossing : ∀ i j, i≠j → ∀ x∈B i,∀ y∈B j, G.Adj x y →
        ∀ a, seed i x=some a → seed j y≠some a)
    (keep : ∀ i,Extends (seed i) old) (pc : ∀ i,ProperPartial G (seed i))
    (outside : ∀ i x,x∉B i → seed i x=old x)
    (charge : ∀ i t,(incoming G e (seed i) t).card ≤ (incoming G e old t).card+1) :
    ∃ p, Extends p old ∧ ProperPartial G p ∧ (∀ i,Extends p (seed i)) ∧
      (∀ i x,x∈B i → p x=seed i x) ∧ (∀ x∉univ.biUnion B,p x=old x) ∧
      ∀ t, let oldHits := incoming G e old t
        let actual := univ.filter (fun i => (incoming G e (seed i) t \ oldHits).Nonempty)
        (incoming G e p t).card ≤ oldHits.card+actual.card ∧
        actual ⊆ univ.filter (fun i => (G.neighborFinset t ∩ B i).Nonempty) := by
  classical
  let existsBlock (x : V) := ∃ i, x∈B i
  let p (x : V) := if h : existsBlock x then seed h.choose x else old x
  have on (i : I) (x : V) (hx : x∈B i) : p x=seed i x := by
    have mem : existsBlock x := ⟨i,hx⟩
    have eq : mem.choose=i := by
      by_contra diff
      exact disjoint_left.mp (apart _ _ diff) mem.choose_spec hx
    simp [p,mem,eq]
  have off (x : V) (hx : ¬existsBlock x) : p x=old x := by simp [p,hx]
  have ext : Extends p old := by
    intro x a prev
    by_cases inside : existsBlock x
    · obtain ⟨i,hi⟩ := inside
      exact (on i x hi).trans (keep i x a prev)
    · exact (off x inside).trans prev
  have retain (i : I) : Extends p (seed i) := by
    intro x a h
    by_cases hx : x∈B i
    · exact (on i x hx).trans h
    · exact ext x a ((outside i x hx).symm.trans h)
  have good : ProperPartial G p := by
    intro x y a adj hx hy
    by_cases first : existsBlock x
    · obtain ⟨i,xi⟩ := first
      have ha := (on i x xi).symm.trans hx
      by_cases second : existsBlock y
      · obtain ⟨j,yj⟩ := second
        have hb := (on j y yj).symm.trans hy
        by_cases same : i=j
        · subst j; exact pc i x y a adj ha hb
        · exact crossing _ _ same _ xi _ yj adj _ ha hb
      · exact pc i x y a adj ha (keep i y a ((off y second).symm.trans hy))
    · have hOld := (off x first).symm.trans hx
      by_cases second : existsBlock y
      · obtain ⟨j,yj⟩ := second
        exact pc j x y a adj (keep j x a hOld) ((on j y yj).symm.trans hy)
      · exact proper x y a adj hOld ((off y second).symm.trans hy)
  refine ⟨p,ext,good,retain,on,fun x hx => off x (fun ⟨i,hi⟩ => hx (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)),?_⟩
  intro t
  let oldHits := incoming G e old t
  let extra (i : I) := incoming G e (seed i) t \ oldHits
  let actual := univ.filter (fun i => (extra i).Nonempty)
  have one (i : I) : (extra i).card≤1 := by
    have subset := ThinCoreSeed.incoming_mono G e (keep i) t
    have eq := card_sdiff_add_card_eq_card subset
    have cap := charge i t
    change (incoming G e (seed i) t \ incoming G e old t).card≤1
    omega
  have contained : incoming G e p t ⊆ oldHits ∪ actual.biUnion extra := by
    intro x hx
    by_cases was : x∈oldHits
    · exact mem_union_left _ was
    apply mem_union_right
    have content := (mem_filter.mp hx).2
    by_cases occurs : existsBlock x
    · obtain ⟨i,xi⟩ := occurs
      have member : x∈extra i := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (on i x xi).symm.trans content⟩,was⟩
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨x,member⟩⟩,member⟩
    · exact False.elim (was (mem_filter.mpr ⟨(mem_filter.mp hx).1,(off x occurs).symm.trans content⟩))
  have few : (actual.biUnion extra).card≤actual.card := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=actual) (f:=fun i => (extra i).card) (g:=fun _ => 1) (fun i _ => one i)
  refine ⟨(card_le_card contained).trans ((card_union_le ..).trans (Nat.add_le_add_left few _)),?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  obtain ⟨fresh,absent⟩ := mem_sdiff.mp hx
  have info := mem_filter.mp fresh
  refine mem_filter.mpr ⟨mem_univ _,⟨x,mem_inter.mpr ⟨info.1,?_⟩⟩⟩
  by_contra offBlock
  exact absent (mem_filter.mpr ⟨info.1,(outside i x offBlock).symm.trans info.2⟩)
end MolloyReed.NearCliqueMatching
end
section
namespace MolloyReed.NearCliqueTransversal
open Finset SparseBatches IndependentExtension NearCliqueMatching ThinBoundaryFinish
open scoped Classical
variable {V U I : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [DecidableEq I] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
def members (l r : U → V) (u : U) : Finset V := {l u,r u}
end MolloyReed.NearCliqueTransversal
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension NearCliqueMatching NearCliqueTransversal ThinBoundaryFinish
open scoped Classical
variable {V U I : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [DecidableEq I] {d : ℕ}
theorem colors (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (degree : ∀t,G.degree t≤d) (Q h : ℕ) (Qp : 0<Q) (large : Q≤d)
    (hp : 0<h) (scale : d+1≤Q*h) (old : V → Option (Fin (d+1)))
    (l r : U → V) (owner : U → I) (T : I → Finset V) (K : I → Finset (Fin (d+1)))
    (distinct : ∀u v,u≠v → Disjoint (members l r u) (members l r v))
    (own : ∀u,∀x∈members l r u,∀i,x∈T i ↔ owner u=i)
    (few : ∀i,2*(univ.filter (fun u => owner u=i)).card≤(K i).card)
    (big : ∀i,256*h≤(K i).card)
    (close : ∀u,∀x∈members l r u,(K (owner u)\available G old x).card≤7*h)
    (boundary : ∀u,∀x∈members l r u,((G.neighborFinset x ∩ univ.biUnion (members l r))\T (owner u)).card≤6*h) :
    ∃f : U → Fin (d+1), (∀u,f u∈K (owner u) ∧ ∀x∈members l r u,f u∈available G old x) ∧
      (∀u v,owner u=owner v → f u=f v → u=v) ∧
      (∀u v,∀x∈members l r u,∀y∈members l r v,G.Adj x y → f u=f v → u=v) ∧
      ∀t,(univ.filter (fun u => t∈receivers G e (f u,l u,r u))).card ≤
        (Q+1)*(2^(8*Q+8))^2 := by
  classical
  let M := members l r
  let counts (i : I) := (univ.filter (fun v => owner v=i)).card
  let crosses (u v : U) := owner u≠owner v ∧ ∃ x∈M u,∃y∈M v,G.Adj x y
  let rel (u v : U) := owner u=owner v ∨ crosses u v
  have flip (u v : U) : rel u v → rel v u := by
    rintro (eq|⟨ne,x,hx,y,hy,adj⟩)
    · exact Or.inl eq.symm
    · exact Or.inr ⟨ne.symm,y,hy,x,hx,adj.symm⟩
  have left (u : U) : l u∈M u := by simp [M,members]
  have right (u : U) : r u∈M u := by simp [M,members]
  have inj (s : U → V) (inside : ∀u,s u∈M u) : Function.Injective s := by
    intro u v eq
    by_contra diff
    exact disjoint_left.mp (distinct _ _ diff) (inside u) (eq ▸ inside v)
  have crossed (u : U) : (univ.filter (crosses u)).card≤12*h := by
    let B (x : V) := (G.neighborFinset x ∩ univ.biUnion M)\T (owner u)
    let X := univ.filter (crosses u)
    have witness (v : X) : ∃y∈M v.val,y∈B (l u) ∪ B (r u) := by
      obtain ⟨ne,x,hx,y,hy,adj⟩ := (mem_filter.mp v.property).2
      have into : y∈B x := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,
        mem_biUnion.mpr ⟨v.val,mem_univ _,hy⟩⟩,fun ht => ne ((own _ _ hy _).mp ht).symm⟩
      rcases (show x=l u ∨ x=r u by simpa [M,members] using hx) with eq|eq
      · exact ⟨y,hy,mem_union_left _ (eq ▸ into)⟩
      · exact ⟨y,hy,mem_union_right _ (eq ▸ into)⟩
    choose target inside send using witness
    have card := Fintype.card_le_of_injective (fun v : X => (⟨target v,send v⟩ : ↥(B (l u) ∪ B (r u))))
      (fun a b eq => by
        apply Subtype.ext
        by_contra diff
        have same : target a=target b := congrArg Subtype.val eq
        exact disjoint_left.mp (distinct _ _ diff) (inside a) (same.symm ▸ inside b))
    rw [Fintype.card_coe,Fintype.card_coe] at card
    have lCap : (B (l u)).card≤6*h := boundary _ _ (left u)
    have rCap : (B (r u)).card≤6*h := boundary _ _ (right u)
    have total := card_union_le (B (l u)) (B (r u))
    change X.card≤12*h
    omega
  have cap (i : I) : counts i≤d+1 := by
    have upper := (K i).card_le_univ
    rw [Fintype.card_fin] at upper
    have lower := few i
    change 2*counts i≤_ at lower
    omega
  obtain ⟨chunk,per⟩ := FailurePackingPairLayers.chunks owner (d+1) h hp cap
  let L (u : U) := K (owner u) ∩ (available G old (l u) ∩ available G old (r u))
  have wide (u : U) : (K (owner u)).card≤(L u).card+14*h := by
    let K' := K (owner u)
    let A := available G old (l u)
    let B := available G old (r u)
    have sub : K' ⊆ L u ∪ ((K'\A) ∪ (K'\B)) := by
      intro a ha
      simp only [L,mem_union,mem_inter,mem_sdiff]
      change (a∈K' ∧ a∈A ∧ a∈B) ∨ (a∈K' ∧ a∉A) ∨ a∈K' ∧ a∉B
      tauto
    have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
    have lCap : (K'\A).card≤7*h := close _ _ (left u)
    have rCap : (K'\B).card≤7*h := close _ _ (right u)
    change K'.card≤(L u).card+14*h
    omega
  have divCap : d/Q≤h := by
    have bound := Nat.div_mul_le_self d Q
    by_contra! no
    have bill := Nat.mul_le_mul_right Q no
    rw [Nat.succ_mul,Nat.mul_comm h Q] at bill
    omega
  have rival (u : U) : (univ.filter (rel u)).card≤counts (owner u)+12*h := by
    have sub : univ.filter (rel u) ⊆ (univ.filter (fun v => owner v=owner u)) ∪ (univ.filter (crosses u)) := by
      intro v hv
      rcases (mem_filter.mp hv).2 with eq|cross
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,cross⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (crossed u) _))
  have phase (u : U) : (univ.filter (fun v => rel u v ∧ chunk v=chunk u)).card≤13*h := by
    have sub : univ.filter (fun v => rel u v ∧ chunk v=chunk u) ⊆
        (univ.filter (fun v => owner v=owner u ∧ chunk v=chunk u)) ∪ (univ.filter (crosses u)) := by
      intro v hv
      obtain ⟨eq|cross,ch⟩ := (mem_filter.mp hv).2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm,ch⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,cross⟩)
    have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (per u) (crossed u)))
    omega
  obtain ⟨f,legal,unique,load⟩ := FailurePackingPairLayers.overlap G e edge degree Q Qp large
    l r (inj l left) (inj r right) rel flip chunk L (13*h) (fun u => by
      have a := wide u
      have b := big (owner u)
      have c := few (owner u)
      change 2*counts (owner u)≤_ at c
      have z := rival u
      omega) phase
  refine ⟨f,?_,fun u v eq => unique u v (Or.inl eq),?_,?_⟩
  · intro u
    obtain ⟨inK,inL⟩ := mem_inter.mp (legal u)
    refine ⟨inK,?_⟩
    intro x hx
    rcases (show x=l u ∨ x=r u by simpa [members] using hx) with eq|eq
    · exact eq ▸ (mem_inter.mp inL).1
    · exact eq ▸ (mem_inter.mp inL).2
  · intro u v x hx y hy adj
    apply unique
    by_cases same : owner u=owner v
    · exact Or.inl same
    · exact Or.inr ⟨same,x,hx,y,hy,adj⟩
  · intro t
    have small : (d+1)/h≤Q := by
      have z : (d+1)/h≤(Q*h)/h := Nat.div_le_div_right scale
      rwa [Nat.mul_div_cancel _ hp] at z
    have cap' := load t
    rw [Fintype.card_fin] at cap'
    exact cap'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right small 1))
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension NearCliqueMatching NearCliqueTransversal ThinBoundaryFinish
open scoped Classical
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {d : ℕ}
theorem write (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (old : V → Option (Fin (d+1))) (proper : ProperPartial G old)
    (l r : U → V) (f : U → Fin (d+1)) (B : ℕ)
    (two : ∀u,l u≠r u) (nonedge : ∀u,¬G.Adj (l u) (r u))
    (distinct : ∀u v,u≠v → Disjoint (members l r u) (members l r v))
    (blank : ∀u,∀x∈members l r u,old x=none) (legal : ∀u,∀x∈members l r u,f u∈available G old x)
    (adjacent : ∀u v,∀x∈members l r u,∀y∈members l r v,G.Adj x y → f u=f v → u=v)
    (impacts : ∀t,(univ.filter (fun u => t∈receivers G e (f u,l u,r u))).card ≤ B) :
    ∃p : V → Option (Fin (d+1)), Extends p old ∧ ProperPartial G p ∧
      (∀u,∀x∈members l r u,p x=some (f u)) ∧ (∀x∉univ.biUnion (members l r),p x=old x) ∧
      ∀t,(incoming G e p t).card≤(incoming G e old t).card+B := by
  classical
  let row (u : U) : Row V d := (f u,l u,r u)
  have one (u : U) : Feasible G e (members l r u) old {row u} := by
    refine ⟨?_,?_⟩
    · intro z hz
      have eq := mem_singleton.mp hz
      subst z
      exact ⟨fun _ h => h,two u,nonedge u,fun x hx => legal u x hx⟩
    · intro z hz a ha diff
      exact False.elim (diff ((mem_singleton.mp hz).trans (mem_singleton.mp ha).symm))
  choose p0 keep pc off wrote load _ using fun u =>
    realize G e edge (members l r u) old {row u} (one u) proper (blank u)
  have painted (u : U) (x : V) (hx : x∈members l r u) : p0 u x=some (f u) :=
    wrote u (row u) (mem_singleton_self _) x hx
  have fixed (u : U) (x : V) (hx : x∉members l r u) : p0 u x=old x := by
    apply off
    simpa [row,ends,members] using hx
  have cross (u v : U) (diff : u≠v) (x : V) (hx : x∈members l r u) (y : V) (hy : y∈members l r v)
      (adj : G.Adj x y) (a : Fin (d+1)) (h : p0 u x=some a) (h' : p0 v y=some a) : False := by
    have eq := Option.some.inj (((painted u x hx).symm.trans h).trans (h'.symm.trans (painted v y hy)))
    exact diff (adjacent u v x hx y hy adj eq)
  obtain ⟨p,ret,good,_,read,no,charges⟩ := merge G e old (members l r) p0 proper distinct cross keep pc fixed load
  have effect (u : U) (x : V) (hx : x∈members l r u) : p x=some (f u) := (read u x hx).trans (painted u x hx)
  refine ⟨p,ret,good,effect,no,?_⟩
  intro t
  have sub : univ.filter (fun u => (incoming G e (p0 u) t \ incoming G e old t).Nonempty) ⊆
      univ.filter (fun u => t∈receivers G e (row u)) := by
    intro u hu
    obtain ⟨x,hit⟩ := (mem_filter.mp hu).2
    obtain ⟨new,absent⟩ := mem_sdiff.mp hit
    obtain ⟨near,match'⟩ := mem_filter.mp new
    have adj := (G.mem_neighborFinset ..).mp near
    have loc : x∈members l r u := by
      by_contra ext
      exact absent (mem_filter.mpr ⟨near,(fixed u x ext).symm.trans match'⟩)
    have lab := match'.symm.trans (painted u x loc)
    have same : edgeColorAt G e x t=edgeColorAt G e t x := by
      simp only [edgeColorAt,dif_pos adj,dif_pos adj.symm]
      exact congrArg some (congrArg e (Subtype.ext Sym2.eq_swap))
    have target : t∈NearCliqueMatching.hit G e x (f u) := mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr adj.symm,same.trans lab⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (show x=l u ∨ x=r u by simpa [members] using loc) with rfl|rfl
    · exact mem_union_left _ target
    · exact mem_union_right _ target
  exact (charges t).1.trans (Nat.add_le_add_left ((card_le_card sub).trans (impacts t)) _)
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.FailurePackingMatching
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
def ends (p : V×V) : Finset V := {p.1,p.2}
def Good (G : SimpleGraph V) (T : Finset V) (P : Finset (V×V)) : Prop :=
  (∀p∈P,p.1∈T ∧ p.2∈T ∧ p.1≠p.2 ∧ ¬G.Adj p.1 p.2) ∧
  ∀p∈P,∀q∈P,p≠q → Disjoint (ends p) (ends q)
theorem maximal_matching (G : SimpleGraph V) (T : Finset V) :
    ∃P : Finset (V×V), Good G T P ∧ 2*P.card≤T.card ∧
      ∀x∈T\P.biUnion ends,∀y∈T\P.biUnion ends,x≠y → G.Adj x y := by
  classical
  let choices := univ.filter (Good G T)
  obtain ⟨P,hP,maximal⟩ := exists_max_image choices card
    (show choices.Nonempty from ⟨∅,by simp [choices,Good]⟩)
  have ok := (mem_filter.mp hP).2
  have count : (P.biUnion ends).card=2*P.card := by
    rw [card_biUnion (fun p hp q hq neq => ok.2 p hp q hq neq)]
    calc _ = ∑ _p∈P,2 := sum_congr rfl (fun p hp => by simp [ends,(ok.1 p hp).2.2.1])
         _ = _ := by simp [Nat.mul_comm]
  have sub : P.biUnion ends ⊆ T := by
    intro x hx
    obtain ⟨p,hp,hit⟩ := mem_biUnion.mp hx
    rcases (show x=p.1 ∨ x=p.2 by simpa [ends] using hit) with rfl|rfl
    · exact (ok.1 p hp).1
    · exact (ok.1 p hp).2.1
  refine ⟨P,ok,count ▸ card_le_card sub,?_⟩
  intro x hx y hy diff
  by_contra absent
  let z := (x,y)
  have apart (p : V×V) (hp : p∈P) : Disjoint (ends z) (ends p) := by
    apply disjoint_left.mpr
    intro t ht inside
    have old := mem_biUnion.mpr ⟨p,hp,inside⟩
    rcases (show t=x ∨ t=y by simpa [ends,z] using ht) with rfl|rfl
    · exact (mem_sdiff.mp hx).2 old
    · exact (mem_sdiff.mp hy).2 old
  have fresh : z∉P := fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨z,h,by simp [z,ends]⟩)
  have valid : Good G T (insert z P) := by
    refine ⟨?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|old
      · exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,diff,absent⟩
      · exact ok.1 _ old
    · intro p hp q hq ne
      rcases mem_insert.mp hp with rfl|old
      · exact apart q ((mem_insert.mp hq).resolve_left ne.symm)
      · rcases mem_insert.mp hq with rfl|prev
        · exact (apart p old).symm
        · exact ok.2 p old q prev ne
  have strict := maximal (insert z P) (mem_filter.mpr ⟨mem_univ _,valid⟩)
  rw [card_insert_of_notMem fresh] at strict
  omega
end MolloyReed.FailurePackingMatching
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension CoreBoundaryLimits
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
theorem outside_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (c p : V → Option (Fin (d+1))) (ext : Extends p c) (K J : Finset (Fin (d+1))) (sub : J⊆K)
    (T : Finset V) (x : V) (inside : ∀y∈T,∀a,p y=some a → a∉J) :
    (J\available G p x).card≤(K\available G c x).card+(blank G c x\T).card := by
  classical
  let B := blank G c x\T
  let bad := PersistentReserve.used B p
  have covers : J\available G p x ⊆ (K\available G c x) ∪ bad := by
    intro a ha
    obtain ⟨ja,missing⟩ := mem_sdiff.mp ha
    by_cases old : a∈available G c x
    · have ex : ∃y,G.Adj x y ∧ p y=some a := by
        by_contra! contra
        exact missing (mem_filter.mpr ⟨mem_univ _,contra⟩)
      obtain ⟨y,adj,hit⟩ := ex
      have empty : c y=none := by
        cases eq : c y with
        | none => rfl
        | some b =>
          have same := Option.some.inj ((ext _ _ eq).symm.trans hit)
          exact False.elim ((mem_filter.mp old).2 y adj (same ▸ eq))
      exact mem_union_right _ (PersistentReserve.mem_used.mpr ⟨y,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,empty⟩,fun ht => inside y ht a hit ja⟩,hit⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨sub ja,old⟩)
  have size : bad.card≤B.card := (card_eraseNone_le _).trans card_image_le
  exact (card_le_card covers).trans ((card_union_le ..).trans (Nat.add_le_add_left size _))
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension NearCliqueTransversal ThinBoundaryFinish CoreBoundaryLimits
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {d : ℕ}
theorem reduce (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (degree : ∀t,G.degree t≤d) (Q h : ℕ) (Qp : 0<Q) (large : Q≤d)
    (hp : 0<h) (scale : d+1≤Q*h) (core old : V → Option (Fin (d+1)))
    (keep : Extends old core) (proper : ProperPartial G old)
    (T : I → Finset V) (K : I → Finset (Fin (d+1)))
    (sep : ∀i j,i≠j → Disjoint (T i) (T j)) (size : ∀i,(T i).card≤(K i).card)
    (big : ∀i,256*h≤(K i).card) (unpainted : ∀i,∀x∈T i,old x=none)
    (near : ∀i,∀x∈T i,(K i\available G core x).card≤h)
    (bound : ∀i,∀x∈T i,(blank G core x\T i).card≤6*h) :
    ∃ (p : V → Option (Fin (d+1))) (R : I → Finset V) (J : I → Finset (Fin (d+1))),
      Extends p old ∧ ProperPartial G p ∧ (∀x∉univ.biUnion T,p x=old x) ∧
      (∀t,(incoming G e p t).card≤(incoming G e old t).card+(Q+1)*(2^(8*Q+8))^2) ∧
      ∀i,R i=(T i).filter (fun x => p x=none) ∧
        (∀x∈R i,∀y∈R i,x≠y → G.Adj x y) ∧ (∀x∈R i,(R i).card≤(available G p x).card) ∧
        J i⊆K i ∧ (K i).card≤2*(J i).card ∧ (R i).card≤(J i).card ∧
        (∀x∈R i,(J i\available G p x).card≤7*h) ∧
        (∀x∈R i,(blank G p x\R i).card≤6*h) ∧
        (∀a∈J i,∀y∈T i,p y≠some a) := by
  classical
  choose P ok half clique using fun i => FailurePackingMatching.maximal_matching G (T i)
  let U := (i : I) × ↥(P i)
  let l (u : U) := u.2.val.1
  let r (u : U) := u.2.val.2
  let owner (u : U) := u.1
  let M := members l r
  have within (u : U) : M u ⊆ T (owner u) := by
    intro x hx
    rcases (show x=l u ∨ x=r u by simpa [M,members] using hx) with eq|eq
    · exact eq ▸ (ok u.1 |>.1 _ u.2.property).1
    · exact eq ▸ (ok u.1 |>.1 _ u.2.property).2.1
  have own (u : U) (x : V) (hx : x∈M u) (i : I) : x∈T i ↔ owner u=i := by
    constructor
    · intro hi
      by_contra ne
      exact disjoint_left.mp (sep _ _ ne) (within u hx) hi
    · intro eq
      exact eq ▸ within u hx
  have distinct (a b : U) (diff : a≠b) : Disjoint (M a) (M b) := by
    rcases a with ⟨i,p⟩
    rcases b with ⟨j,q⟩
    by_cases same : i=j
    · subst j
      exact (ok i).2 p.val p.property q.val q.property (fun eq => diff (congrArg (Sigma.mk i) (Subtype.ext eq)))
    · exact (sep i j same).mono (within ⟨i,p⟩) (within ⟨j,q⟩)
  have counts (i : I) : (univ.filter (fun u : U => owner u=i)).card≤(P i).card := by
    apply card_le_card_of_injOn (fun u : U => u.2.val)
    · intro u hu
      rcases u with ⟨j,p⟩
      have eq : j=i := (mem_filter.mp hu).2
      exact eq ▸ p.property
    · intro a ha b hb eq
      rcases a with ⟨j,p⟩
      rcases b with ⟨k,q⟩
      have eq' : j=k := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      subst k
      exact congrArg (Sigma.mk j) (Subtype.ext eq)
  have original (i : I) (x : V) (hx : x∈T i) : core x=none := by
    cases eq : core x with
    | none => rfl
    | some a => have z := keep x a eq; simp [unpainted i x hx] at z
  have close (u : U) (x : V) (hx : x∈M u) : (K (owner u)\available G old x).card≤7*h := by
    have bill := outside_loss G core old keep (K (owner u)) (K (owner u)) (Subset.rfl) (T (owner u)) x
      (fun y hy a val => by simp [unpainted _ _ hy] at val)
    have a := near _ x (within u hx)
    have b := bound _ x (within u hx)
    omega
  have boundary (u : U) (x : V) (hx : x∈M u) :
      ((G.neighborFinset x ∩ univ.biUnion M)\T (owner u)).card≤6*h := by
    refine (card_le_card ?_).trans (bound _ x (within u hx))
    intro y hy
    obtain ⟨old',out⟩ := mem_sdiff.mp hy
    obtain ⟨adj,ins⟩ := mem_inter.mp old'
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp ins
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨adj,original _ _ (within v hit)⟩,out⟩
  obtain ⟨f,legal,_,safe,impacts⟩ := colors G e edge degree Q h Qp large hp scale old l r owner T K
    distinct own (fun i => (Nat.mul_le_mul_left 2 (counts i)).trans ((half i).trans (size i))) big close boundary
  obtain ⟨p,ret,good,paint,no,load⟩ := write G e edge old proper l r f _ (fun u => (ok u.1 |>.1 _ u.2.property).2.2.1)
    (fun u => (ok u.1 |>.1 _ u.2.property).2.2.2) distinct (fun u x hx => unpainted _ _ (within u hx))
    (fun u => (legal u).2) safe impacts
  let R (i : I) := T i\(P i).biUnion FailurePackingMatching.ends
  let used (i : I) := (univ.filter (fun u : U => owner u=i)).image f
  let J (i : I) := K i\used i
  have painted (i : I) (x : V) (hx : x∈(P i).biUnion FailurePackingMatching.ends) :
      ∃u : U,owner u=i ∧ p x=some (f u) := by
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp hx
    exact ⟨⟨i,⟨q,hq⟩⟩,rfl,paint ⟨i,⟨q,hq⟩⟩ x hit⟩
  have off (i : I) (x : V) (hx : x∈R i) : p x=none := by
    rw [no,unpainted i x (mem_sdiff.mp hx).1]
    intro hit
    obtain ⟨u,_,inRow⟩ := mem_biUnion.mp hit
    rcases u with ⟨j,q⟩
    have same : j=i := (own ⟨j,q⟩ x inRow i).mp (mem_sdiff.mp hx).1
    subst j
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨q.val,q.property,inRow⟩)
  have remain (i : I) : R i=(T i).filter (fun x => p x=none) := by
    ext x
    constructor
    · exact fun hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,off i x hx⟩
    · intro hx
      refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
      intro hit
      obtain ⟨u,_,val⟩ := painted i x hit
      simp [(mem_filter.mp hx).2] at val
  have absent (i : I) (y : V) (hy : y∈T i) (a : Fin (d+1)) (val : p y=some a) : a∉J i := by
    by_cases hit : y∈(P i).biUnion FailurePackingMatching.ends
    · obtain ⟨u,mem,eq⟩ := painted i y hit
      exact fun ha => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,mem⟩,Option.some.inj (eq.symm.trans val)⟩)
    · have eq := off i y (mem_sdiff.mpr ⟨hy,hit⟩)
      simp [eq] at val
  have ext : Extends p core := fun x a val => ret x a (keep x a val)
  refine ⟨p,R,J,ret,good,?_,load,?_⟩
  · intro x outside
    apply no
    intro hit
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hit
    exact outside (mem_biUnion.mpr ⟨owner u,mem_univ _,within u hu⟩)
  · intro i
    have charge : (used i).card≤(P i).card := card_image_le.trans (counts i)
    have reserve : (K i).card≤(J i).card+(P i).card := by
      have count := card_sdiff_add_card_inter (K i) (used i)
      have fill := (card_le_card (inter_subset_right : K i ∩ used i ⊆ used i)).trans charge
      change _≤(K i\used i).card+_
      omega
    have count' : ((P i).biUnion FailurePackingMatching.ends).card=2*(P i).card := by
      rw [card_biUnion (fun p hp q hq neq => (ok i).2 p hp q hq neq)]
      calc _ = ∑ _p∈P i,2 := sum_congr rfl (fun p hp => by simp [FailurePackingMatching.ends,(ok i |>.1 _ hp).2.2.1])
           _ = _ := by simp [Nat.mul_comm]
    have sub : (P i).biUnion FailurePackingMatching.ends ⊆ T i := by
      intro x hx
      obtain ⟨q,hq,hit⟩ := mem_biUnion.mp hx
      exact within ⟨i,⟨q,hq⟩⟩ hit
    have partition := card_sdiff_add_card_eq_card sub
    change (R i).card+_= (T i).card at partition
    have count := size i
    refine ⟨remain i,clique i,?_,sdiff_subset,by omega,by omega,?_,?_,fun a ha y hy eqa => absent i y hy a eqa ha⟩
    · intro x hx
      have sub' : (R i).erase x ⊆ blank G p x := by
        intro y hy
        obtain ⟨diff,mem⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (clique i x hx y mem diff.symm),off i y mem⟩
      have cap := card_le_card sub'
      rw [card_erase_of_mem hx] at cap
      have b := ProfileCliqueFinish.blank_neighbors_succ_le G p x (degree x)
      omega
    · intro x hx
      have bill := outside_loss G core p ext (K i) (J i) sdiff_subset (T i) x (absent i)
      have a := near i x (mem_sdiff.mp hx).1
      have b := bound i x (mem_sdiff.mp hx).1
      omega
    · intro x hx
      refine (card_le_card ?_).trans (bound i x (mem_sdiff.mp hx).1)
      intro y hy
      obtain ⟨bl,out⟩ := mem_sdiff.mp hy
      obtain ⟨adj,empty⟩ := mem_filter.mp bl
      have oldBlank : core y=none := by
        cases eq : core y with
        | none => rfl
        | some a => have z := ext y a eq; simp [empty] at z
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨adj,oldBlank⟩,fun ht => out ?_⟩
      rw [remain]
      exact mem_filter.mpr ⟨ht,empty⟩
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension ThinBoundaryFinish CoreBoundaryLimits FailurePacking
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
theorem packed (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (degree : ∀t,G.degree t≤d) (Q n g h : ℕ) (Qp : 0<Q) (large : Q≤d)
    (hp : 0<h) (scale : d+1≤Q*h) (floorSize : 257*h≤n) (core old : V → Option (Fin (d+1)))
    (keep : Extends old core) (proper : ProperPartial G old) (F : Finset V)
    (P : Partition G core F n g h h) (unpainted : ∀T∈P.blocks,∀x∈T,old x=none) :
    ∃ (p : V → Option (Fin (d+1))) (R : ↥P.blocks → Finset V) (J : ↥P.blocks → Finset (Fin (d+1))),
      Extends p old ∧ ProperPartial G p ∧ (∀x∉P.blocks.biUnion id,p x=old x) ∧
      (∀t,(incoming G e p t).card≤(incoming G e old t).card+(Q+1)*(2^(8*Q+8))^2) ∧
      ∀T : ↥P.blocks,R T=T.val.filter (fun x => p x=none) ∧
        (∀x∈R T,∀y∈R T,x≠y → G.Adj x y) ∧ (∀x∈R T,(R T).card≤(available G p x).card) ∧
        (R T).card≤(J T).card ∧ n≤2*(J T).card+h ∧
        (∀x∈R T,(J T\available G p x).card≤7*h) ∧
        (∀x∈R T,(blank G p x\R T).card≤6*h) ∧
        (∀a∈J T,∀y∈T.val,p y≠some a) ∧
        (∀a∈J T,(T.val.filter (fun x => a∉available G core x)).card≤h) := by
  classical
  choose K size floor' near cols boundary using fun i : ↥P.blocks => (P.good i.val i.property).2
  obtain ⟨p,R,J,ext,pc,off,load,detail⟩ := reduce G e edge degree Q h Qp large hp scale core old keep proper
    (fun i : ↥P.blocks => i.val) K
    (fun i j ne => P.separate i.val i.property j.val j.property (fun eq => ne (Subtype.ext eq))) size
    (fun i => by have hi := floor' i; omega) (fun i => unpainted i.val i.property)
    near (fun i x hx => by have hi := boundary i x hx; omega)
  refine ⟨p,R,J,ext,pc,?_,load,?_⟩
  · intro x outside
    apply off
    intro hit
    obtain ⟨i,_,inside⟩ := mem_biUnion.mp hit
    exact outside (mem_biUnion.mpr ⟨i.val,i.property,inside⟩)
  · intro T
    obtain ⟨rem,clique,wide,sub,half,sz,loss,external,fresh⟩ := detail T
    refine ⟨rem,clique,wide,sz,?_,loss,external,fresh,fun a ha => cols T a (sub ha)⟩
    have oldFloor := floor' T
    omega
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.FailurePacking
open Finset SparseBatches MixedExtensionFinish
open scoped Classical
noncomputable def density (R : ℕ) : ℝ := 1/(2*(R:ℝ)^3)^2
theorem scale_numbers (k Q R : ℕ) (Qp : 0<Q) (scale : 65536*Q≤R) (big : R^3≤k) :
    let n := k/Q
    let g := k/R^3
    let h := R^2*g
    0<g ∧ g≤h ∧ 65536*h≤n ∧ k≤(2*R^3)*g ∧
      g*g+k*g≤h*h ∧ k*(n-4*h)+2*k*(g*g)≤h*h*(n-4*h) ∧ density R*(k:ℝ)^2≤(g*g:ℕ) := by
  intro n g h
  have largeR : 8≤R := by omega
  have Rp : 0<R := by omega
  have gp : 0<g := Nat.div_pos big (by positivity)
  have lower : g*R^3≤k := Nat.div_mul_le_self k _
  have kp := Nat.lt_mul_div_succ k (by positivity : 0<R^3)
  have upper : k≤(2*R^3)*g := calc
    k ≤ R^3*(g+1) := kp.le
    _ ≤ R^3*(g+g) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have gs : g≤h := by
    calc g = 1*g := by simp
         _ ≤ R^2*g := Nat.mul_le_mul_right _ (Nat.pow_pos Rp)
  have floor : 65536*h≤n := by
    apply (Nat.le_div_iff_mul_le Qp).mpr
    have mul := Nat.mul_le_mul_right (R^2*g) scale
    dsimp only [h]
    nlinarith only [mul,lower]
  have r3 : 1≤R^3 := Nat.pow_pos Rp
  have grow : 8*R^3≤R^4 := by
    calc _ ≤ R*R^3 := Nat.mul_le_mul_right _ largeR
         _ = _ := by ring
  have a : (1+2*R^3)*(g*g) ≤ R^4*(g*g) :=
    Nat.mul_le_mul_right _ (by omega)
  have budget₁ : g*g+k*g ≤ h*h := by
    have b := Nat.mul_le_mul_right g upper
    dsimp only [h]
    nlinarith only [a,b]
  have hr : 8*R≤h := calc
    _ ≤ R*R := Nat.mul_le_mul_right R largeR
    _ ≤ (R*R)*g := Nat.le_mul_of_pos_right _ gp
    _ = _ := by dsimp [h]; ring
  have kh : k≤2*R*h := by dsimp [h]; nlinarith only [upper]
  have cheap : 2*k≤h*h := by
    have mul := Nat.mul_le_mul_right h hr
    nlinarith only [kh,mul]
  have rpower : R≤R^3 := Nat.le_self_pow (by decide : 3 ≠ 0) R
  have mult : 8*R*(g*g) ≤ R^4*(g*g) :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 8 rpower).trans grow)
  have pcost : 4*k*(g*g)≤h*h*h := by
    have b := Nat.mul_le_mul_right (4*(g*g)) kh
    have m := Nat.mul_le_mul_right h mult
    change 4*k*(g*g)≤(R^2*g)*(R^2*g)*h
    nlinarith only [b,m]
  have enough : h≤n-4*h := by omega
  have budget₂ : k*(n-4*h)+2*k*(g*g)≤h*h*(n-4*h) := by
    have half := Nat.mul_le_mul_right (n-4*h) cheap
    have cap := Nat.mul_le_mul_left (h*h) enough
    nlinarith only [pcost,half,cap]
  refine ⟨gp,gs,floor,upper,budget₁,budget₂,?_⟩
  have u : (k:ℝ)≤(2*(R:ℝ)^3)*(g:ℝ) := by exact_mod_cast upper
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg k) u 2
  have positive : (0:ℝ)<R := by exact_mod_cast Rp
  unfold density
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  nlinarith only [sq]
theorem palette_le_mul_width (k Q R : ℕ) (Qp : 0<Q) (scale : 65536*Q≤R) (big : R^3≤k) :
    k≤(2*R)*(R^2*(k/R^3)) := by
  have upper := (scale_numbers k Q R Qp scale big).2.2.2.1
  change k≤2*R^3*(k/R^3) at upper
  calc _ ≤ _ := upper
       _ = _ := by ring
end MolloyReed.FailurePacking
end
section
namespace MolloyReed.PackingSeedTransfer
open Finset SparseBatches MixedExtensionFinish SeparatedCliqueExtension ThinBoundaryFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ}
omit [Fintype V] [DecidableEq V] in
theorem blank_before {C : Type} {p c : V → Option C} (ext : Extends p c) {x : V}
    (b : p x=none) : c x=none := by
  cases h : c x with
  | none => rfl
  | some a => have z := ext x a h; simp [b] at z
omit [DecidableEq V] in
theorem list_mono {p c : V → Option (Fin k)} (ext : Extends p c) (x : V) :
    available G p x ⊆ available G c x := by
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,fun y adj h => (mem_filter.mp ha).2 y adj (ext y a h)⟩
theorem scores (c p : V → Option (Fin k)) (U : Finset V) (ext : Extends p c)
    (same : ∀ x∉U,p x=c x) (v : V) :
    MixedExtensionWitness.mass (opportunity G p v) ≤ MixedExtensionWitness.mass (opportunity G c v) +
      (CoreBoundaryLimits.blank G p v).card*(G.neighborFinset v ∩ U).card ∧
    BlankPairWitness.mass G (BlankPairFinish.legal G p) v ≤
      BlankPairWitness.mass G (BlankPairFinish.legal G c) v := by
  classical
  let L := available G c
  let P := available G p
  let N := CoreBoundaryLimits.blank G p v
  let u := (G.neighborFinset v ∩ U).card
  have loss : (L v \ P v).card ≤ u := by
    have eq := card_sdiff_add_card_eq_card (list_mono G ext v)
    have h := ThinCoreSeed.palette_loss G c p U same v
    change (L v \ P v).card+(P v).card=(L v).card at eq
    change (L v).card ≤ (P v).card+u at h
    omega
  have each (x : V) : (P x \ P v).card ≤ (L x \ L v).card+u := by
    have sub : P x \ P v ⊆ (L x \ L v) ∪ (L v \ P v) := by
      intro a ha
      obtain ⟨inX,outV⟩ := mem_sdiff.mp ha
      by_cases was : a∈L v
      · exact mem_union_right _ (mem_sdiff.mpr ⟨was,outV⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨list_mono G ext x inX,was⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left loss _))
  have sub : N ⊆ CoreBoundaryLimits.blank G c v := by
    intro x hx
    obtain ⟨adj,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨adj,blank_before ext b⟩
  constructor
  · rw [CoreBoundaryLimits.mixed_mass,CoreBoundaryLimits.mixed_mass]
    calc
      _ ≤ ∑ x ∈ N, ((L x \ L v).card+u) := sum_le_sum (fun x _ => each x)
      _ = (∑ x ∈ N,(L x \ L v).card)+N.card*u := by simp [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset sub) _
  · apply sum_le_sum
    intro a _
    apply card_le_card
    intro h hh
    obtain ⟨nh,legal⟩ := mem_filter.mp hh
    apply mem_filter.mpr
    refine ⟨nh,fun x hx => ?_⟩
    obtain ⟨blank,fresh⟩ := legal x hx
    exact ⟨blank_before ext blank,fun seen => fresh (by
      obtain ⟨y,hy,col⟩ := PersistentReserve.mem_used.mp seen
      exact PersistentReserve.mem_used.mpr ⟨y,hy,ext y a col⟩)⟩
theorem prepare {δ : ℝ} (pos : 0<δ) (Q : ℕ) (Qp : 0<Q) :
    ∃ K P : ℕ, 0<P ∧ 8*P≤K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), K≤d → (∀ v,G.degree v≤d) → ∀ e : G.edgeSet → Fin (d+1), EdgeProper G e →
      ∀ core : V → Option (Fin (d+1)), ProperPartial G core →
      ∃ (p : V → Option (Fin (d+1))),
        Extends p core ∧ ProperPartial G p ∧
        (∀ t,(incoming G e p t).card≤(incoming G e core t).card+1) ∧
        (∀ v,(available G core v).card≤(available G p v).card+d/Q) ∧
        (∀ v∈FailureSetExtension.failures G δ core,
          (MixedExtensionWitness.mass (opportunity G p v):ℝ) <
            δ*((d+1:ℕ):ℝ)^2 + (d:ℝ)*(d/Q:ℕ) ∧
          (BlankPairWitness.mass G (BlankPairFinish.legal G p) v:ℝ) < δ*((d+1:ℕ):ℝ)^3) ∧
        ∀ w : V → Option (Fin (d+1)), Extends w p → ∀ v, Routes G δ core v →
          d/P ≤ {a | ∀ x,G.Adj v x → w x≠some a}.ncard := by
  obtain ⟨K,P,Pp,large,_,seed⟩ := ThinCoreSeed.prepare pos Q Qp
  refine ⟨K,P,Pp,large,?_⟩
  intro W _ _ H _ d hd deg e edge core proper
  obtain ⟨p,U,ext,pp,same,inc,thin,durable⟩ := seed H d hd deg e edge core proper
  have cap (v : W) : (H.neighborFinset v ∩ U).card≤d/Q := (Nat.le_add_right ..).trans (thin v)
  refine ⟨p,ext,pp,inc,fun v => (ThinCoreSeed.palette_loss H core p U same v).trans
    (Nat.add_le_add_left (cap v) _),?_,durable⟩
  intro v hv
  have bad := (mem_filter.mp hv).2.2
  have m : (MixedExtensionWitness.mass (opportunity H core v):ℝ)<δ*((d+1:ℕ):ℝ)^2 :=
    lt_of_not_ge (fun yes => bad (Or.inr (Or.inl yes)))
  have b : (BlankPairWitness.mass H (BlankPairFinish.legal H core) v:ℝ)<δ*((d+1:ℕ):ℝ)^3 :=
    lt_of_not_ge (fun yes => bad (Or.inr (Or.inr yes)))
  obtain ⟨mix,pair⟩ := scores H core p U ext same v
  have size : (CoreBoundaryLimits.blank H p v).card≤d :=
    (card_filter_le ..).trans ((H.card_neighborFinset_eq_degree v).le.trans (deg v))
  have fee := mix.trans (Nat.add_le_add_left (Nat.mul_le_mul size (cap v)) _)
  exact ⟨(by exact_mod_cast fee : (MixedExtensionWitness.mass (opportunity H p v):ℝ) ≤
    MixedExtensionWitness.mass (opportunity H core v)+(d:ℝ)*(d/Q:ℕ)).trans_lt (add_lt_add_left m _),
    (by exact_mod_cast pair : (BlankPairWitness.mass H (BlankPairFinish.legal H p) v:ℝ) ≤
      BlankPairWitness.mass H (BlankPairFinish.legal H core) v).trans_lt b⟩
end MolloyReed.PackingSeedTransfer
end
section
namespace MolloyReed.OrderedFailureSlack
open Finset SparseBatches ThinBoundaryFinish
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d : ℕ}
theorem color (p : V → Option (Fin (d+1))) (T : Finset V) (level : V → ℕ) (M q : ℕ) (qp : 0<q)
    (large : 8*q≤d) (deg : ∀ x,G.degree x≤d) (e : G.edgeSet → Fin (d+1)) (edge : EdgeProper G e)
    (proper : ProperPartial G p) (blank : ∀ x∈T,p x=none) (height : ∀ x∈T,level x<M)
    (room : ∀ x∈T,((G.neighborFinset x ∩ T).filter (fun y => level y≤level x)).card + d/q ≤
      (available G p x).card) :
    ∃ c, Extends c p ∧ ProperPartial G c ∧ (∀ x∉T,c x=p x) ∧ (∀ x∈T,c x≠none) ∧
      ∀ t,(incoming G e c t).card≤(incoming G e p t).card+M*(2^(8*(8*q)+8)) := by
  classical
  let cost := 2^(8*(8*q)+8)
  let earlier (j : ℕ) := T.filter (fun y => level y<j)
  have build (j : ℕ) : ∃ c, Extends c p ∧ ProperPartial G c ∧ (∀ x∉earlier j,c x=p x) ∧
      (∀ x∈earlier j,c x≠none) ∧ ∀ t,(incoming G e c t).card≤(incoming G e p t).card+j*cost := by
    induction j with
    | zero => exact ⟨p,fun _ _ h => h,proper,fun _ _ => rfl,by simp [earlier],fun _ => by simp⟩
    | succ j ih =>
      obtain ⟨w,ext,wp,off,done,load⟩ := ih
      let S := T.filter (fun y => level y=j)
      have vacant (x : V) (hx : x∈S) : w x=none := by
        obtain ⟨inT,lv⟩ := mem_filter.mp hx
        have notEarlier : x∉earlier j := fun z => by have h := (mem_filter.mp z).2; omega
        exact (off x notEarlier).trans (blank x inT)
      have enough (x : V) (hx : x∈S) :
          (S.filter (G.Adj x)).card + d/q ≤ (available G w x).card := by
        obtain ⟨inT,lv⟩ := mem_filter.mp hx
        have loss := ThinCoreSeed.palette_loss G p w (earlier j) off x
        let N := G.neighborFinset x
        let front := S.filter (G.Adj x)
        have disj : Disjoint front (N ∩ earlier j) := by
          apply disjoint_left.mpr
          intro y hy he
          have a := (mem_filter.mp (mem_filter.mp hy).1).2
          have b := (mem_filter.mp (mem_inter.mp he).2).2
          omega
        have sub : front ∪ (N ∩ earlier j) ⊆ (N ∩ T).filter (fun y => level y≤level x) := by
          intro y hy
          rcases mem_union.mp hy with f|old
          · obtain ⟨ys,adj⟩ := mem_filter.mp f
            obtain ⟨yt,ly⟩ := mem_filter.mp ys
            exact mem_filter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,yt⟩,by omega⟩
          · obtain ⟨yn,ye⟩ := mem_inter.mp old
            obtain ⟨yt,ly⟩ := mem_filter.mp ye
            exact mem_filter.mpr ⟨mem_inter.mpr ⟨yn,yt⟩,by omega⟩
        have count := card_le_card sub
        rw [card_union_of_disjoint disj] at count
        have orig := room x inT
        change front.card+d/q≤_
        change (available G p x).card≤(available G w x).card+(N∩earlier j).card at loss
        change ((N∩T).filter _).card + d/q ≤ _ at orig
        omega
      obtain ⟨c,cw,cp,same,wrote,inc⟩ := ExceptionalSlack.color_from_internal_slack G q qp d large
        e deg edge w wp S vacant (available G w) (fun _ _ _ a => (mem_filter.mp a).2) enough
      refine ⟨c,fun x a h => cw x a (ext x a h),cp,?_,?_,?_⟩
      · intro x outside
        have old : x∉earlier j := fun z => outside (mem_filter.mpr ⟨(mem_filter.mp z).1,
          (mem_filter.mp z).2.trans (Nat.lt_succ_self j)⟩)
        have new : x∉S := fun z => outside (mem_filter.mpr ⟨(mem_filter.mp z).1,
          (mem_filter.mp z).2 ▸ Nat.lt_succ_self j⟩)
        exact (same x new).trans (off x old)
      · intro x hx b
        obtain ⟨inT,lv⟩ := mem_filter.mp hx
        by_cases eq : level x=j
        · obtain ⟨a,_,paint⟩ := wrote x (mem_filter.mpr ⟨inT,eq⟩)
          simp [b] at paint
        · exact done x (mem_filter.mpr ⟨inT,by omega⟩) (PackingSeedTransfer.blank_before cw b)
      · intro t
        exact (inc t).trans ((Nat.add_le_add_right (load t) cost).trans_eq (by rw [Nat.succ_mul,Nat.add_assoc]))
  have all : earlier M=T := filter_true_of_mem height
  simpa [all,cost] using build M
theorem partition {p : V → Option (Fin (d+1))} {F : Finset V} {n g h s : ℕ}
    (part : FailurePacking.Partition G p F n g h s) (blank : ∀ x∈F,p x=none)
    (q M : ℕ) (qp : 0<q) (coarse : (d+1)/g < M) (margin : d/q ≤ s)
    (large : 8*q≤d) (deg : ∀ x,G.degree x≤d) (e : G.edgeSet → Fin (d+1)) (edge : EdgeProper G e)
    (proper : ProperPartial G p) :
    ∃ c, Extends c p ∧ ProperPartial G c ∧ (∀ x∉part.slack,c x=p x) ∧ (∀ x∈part.slack,c x≠none) ∧
      ∀ t,(incoming G e c t).card≤(incoming G e p t).card+M*(2^(8*(8*q)+8)) := by
  let rank := FailurePacking.tag G p g
  have bounded (x : V) : rank x<M := by
    have cap : (available G p x).card≤d+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact (Nat.div_le_div_right cap).trans_lt coarse
  have positive : 0<M := Nat.zero_lt_of_lt coarse
  apply color G p part.slack (fun x => M-1-rank x) M q qp large deg e edge proper
    (fun x hx => blank x (part.slack_sub hx)) (fun x _ => by omega)
  intro x hx
  apply le_trans _ (part.room x hx)
  apply Nat.add_le_add _ margin
  apply card_le_card
  intro y hy
  obtain ⟨near,levels⟩ := mem_filter.mp hy
  obtain ⟨adj,inside⟩ := mem_inter.mp near
  exact mem_inter.mpr ⟨adj,mem_filter.mpr ⟨inside,by
    have a := bounded x
    have b := bounded y
    change rank x≤rank y
    omega⟩⟩
end MolloyReed.OrderedFailureSlack
end
section
namespace MolloyReed.FailurePackingPairs
open Finset SparseBatches IndependentExtension ThinBoundaryFinish CoreBoundaryLimits FailurePacking
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
def reductionCost (R : ℕ) :=
  (2*R^3+1)*2^(8*(8*(2*R))+8) + (2*R+1)*(2^(8*(2*R)+8))^2
theorem reduce_all (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet → Fin (d+1))
    (edge : EdgeProper G e) (deg : ∀t,G.degree t≤d) (Q R : ℕ) (Qp : 0<Q) (scale : 65536*Q≤R)
    (degreeScale : R^3≤d+1) (core : V → Option (Fin (d+1))) (proper : ProperPartial G core)
    (F : Finset V) (blankAt : ∀x∈F,core x=none)
    (P : Partition G core F ((d+1)/Q) ((d+1)/R^3) (R^2*((d+1)/R^3)) (R^2*((d+1)/R^3))) :
    let n := (d+1)/Q
    let h := R^2*((d+1)/R^3)
    ∃ (p : V → Option (Fin (d+1))) (S : ↥P.blocks → Finset V) (J : ↥P.blocks → Finset (Fin (d+1))),
      Extends p core ∧ ProperPartial G p ∧ (∀x∉F,p x=core x) ∧ (∀x∈P.slack,p x≠none) ∧
      (∀t,(incoming G e p t).card≤(incoming G e core t).card+reductionCost R) ∧
      F.filter (fun x => p x=none)=univ.biUnion S ∧
      ∀T : ↥P.blocks,S T=T.val.filter (fun x => p x=none) ∧
        (∀x∈S T,∀y∈S T,x≠y → G.Adj x y) ∧ (∀x∈S T,(S T).card≤(available G p x).card) ∧
        (S T).card≤(J T).card ∧ n≤2*(J T).card+h ∧
        (∀x∈S T,(J T\available G p x).card≤7*h) ∧
        (∀x∈S T,(blank G p x\S T).card≤6*h) ∧
        (∀a∈J T,∀y∈T.val,p y≠some a) ∧
        (∀a∈J T,(T.val.filter (fun x => a∉available G core x)).card≤h) := by
  intro n h
  let g := (d+1)/R^3
  obtain ⟨gp,gs,floor',upper,_⟩ := scale_numbers (d+1) Q R Qp scale degreeScale
  change 0<g at gp
  change g≤h at gs
  change 65536*h≤n at floor'
  change d+1≤2*R^3*g at upper
  have largeR : 17≤R := by omega
  have Rp : 0<R := by omega
  have cube : R*R≤R^3 := calc
    _ ≤ (R*R)*R := Nat.le_mul_of_pos_right _ Rp
    _ = _ := by ring
  have high := Nat.mul_le_mul_right R largeR
  have huge : 8*(2*R)≤d := by omega
  have ratio : d+1≤(2*R)*h := palette_le_mul_width (d+1) Q R Qp scale degreeScale
  have margin : d/(2*R)≤h := Nat.div_le_of_le_mul (by omega)
  have coarse : (d+1)/g < 2*R^3+1 := Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by simpa only [mul_comm g] using upper))
  obtain ⟨w,ret,wp,off,done,load⟩ := OrderedFailureSlack.partition G P blankAt (2*R) (2*R^3+1) (by omega)
    coarse margin huge deg e edge proper
  have blankBlock (T : Finset V) (ht : T∈P.blocks) (x : V) (hx : x∈T) : w x=none :=
    (off x (fun inSlack => disjoint_left.mp (P.apart T ht) inSlack hx)).trans (blankAt x (P.block_sub T ht hx))
  obtain ⟨p,S,J,ext,pp,no,fee,info⟩ := packed G e edge deg (2*R) n g h (by omega) (by omega) (by omega)
    ratio (by omega) core w ret wp F P blankBlock
  have slackDone (x : V) (hx : x∈P.slack) : p x≠none :=
    fun empty => done x hx (PackingSeedTransfer.blank_before ext empty)
  refine ⟨p,S,J,fun x a val => ext x a (ret x a val),pp,?_,slackDone,?_,?_,info⟩
  · intro x outside
    refine (no x ?_).trans (off x (fun h => outside (P.slack_sub h)))
    intro hit
    obtain ⟨T,ht,hx⟩ := mem_biUnion.mp hit
    exact outside (P.block_sub T ht hx)
  · intro t
    have slack := load t
    have matching := fee t
    unfold reductionCost
    omega
  · ext x
    constructor
    · intro hx
      obtain ⟨inF,empty⟩ := mem_filter.mp hx
      rcases P.covers x inF with passing|⟨T,ht,inT⟩
      · exact False.elim (slackDone x passing empty)
      · refine mem_biUnion.mpr ⟨⟨T,ht⟩,mem_univ _,?_⟩
        rw [(info ⟨T,ht⟩).1]
        exact mem_filter.mpr ⟨inT,empty⟩
    · intro hx
      obtain ⟨T,_,mem⟩ := mem_biUnion.mp hx
      rw [(info T).1] at mem
      obtain ⟨inT,empty⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨P.block_sub T.val T.property inT,empty⟩
end MolloyReed.FailurePackingPairs
end
section
namespace MolloyReed.UnrestrictedFailureFill
open FailurePacking
theorem table_numbers (k Q R A : ℕ) (Qp : 0<Q) (scale : 65536*Q≤R) (cross : 6*A≤R) (large : R^3≤k) :
    let n := k/Q
    let h := R^2*(k/R^3)
    A*(6*h)≤k ∧ ∀j : ℕ,n≤2*j+h → 16*(k/(512*Q)+3*(7*h)+1)+2*(7*h)≤j := by
  intro n h
  obtain ⟨gp,gs,floor',_⟩ := scale_numbers k Q R Qp scale large
  change 65536*h≤n at floor'
  change k/R^3≤h at gs
  have lower := Nat.div_mul_le_self k (R^3)
  have pay : A*(6*h)≤k := calc
    _ = (6*A)*h := by ring
    _ ≤ R*h := Nat.mul_le_mul_right _ cross
    _ = (k/R^3)*R^3 := by dsimp [h]; ring
    _ ≤ k := lower
  have bench : 512*(k/(512*Q))≤n := by
    apply (Nat.le_div_iff_mul_le Qp).mpr
    calc _ = (k/(512*Q))*(512*Q) := by ring
         _ ≤ _ := Nat.div_mul_le_self k (512*Q)
  refine ⟨pay,?_⟩
  intro j hj
  change 0<k/R^3 at gp
  omega
end MolloyReed.UnrestrictedFailureFill
end
section
namespace MolloyReed.RestrictedSwitching
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]
variable (block : X → I) (allow : X → Finset X)
def holes (x : X) := univ.filter (fun a => block a=block x ∧ x∉allow a)
def donors (p : Equiv.Perm X) (F : Finset X) (x c : X) :=
  ((allow c) \ F).filter (fun y => x∈allow (p y))
theorem enough (s h : ℕ) (p : Equiv.Perm X) (F : Finset X) (x c : X)
    (legalBlock : ∀ a y, y∈allow a → block y=block a)
    (keeps : ∀ y, block (p y)=block y) (same : block x=block c)
    (cap : F.card≤h) (room : s+h+(holes block allow x).card ≤ (allow c).card) :
    s ≤ (donors allow p F x c).card := by
  classical
  have sub : allow c ⊆ (donors allow p F x c ∪ F) ∪ (holes block allow x).image p.symm := by
    intro y yc
    by_cases inF : y∈F
    · exact mem_union_left _ (mem_union_right _ inF)
    by_cases ok : x∈allow (p y)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yc,inF⟩,ok⟩))
    · apply mem_union_right
      exact mem_image.mpr ⟨p y,mem_filter.mpr ⟨mem_univ _,(keeps y).trans ((legalBlock c y yc).trans same.symm),ok⟩,
        p.symm_apply_apply y⟩
  have count := (card_le_card sub).trans (card_union_le ..)
  have both := card_union_le (donors allow p F x c) F
  have im : ((holes block allow x).image p.symm).card ≤ (holes block allow x).card := card_image_le
  omega
omit [Fintype X] [DecidableEq I] in
theorem swap_keeps (p : Equiv.Perm X) (x y : X) (same : block x=block y)
    (keeps : ∀ z, block (p z)=block z) : ∀ z, block (((Equiv.swap x y).trans p) z)=block z := by
  intro z
  by_cases a : z=x
  · subst z; simpa using (keeps y).trans same.symm
  by_cases b : z=y
  · subst z; simpa using (keeps x).trans same
  simpa [Equiv.swap_apply_of_ne_of_ne a b] using keeps z
omit [Fintype X] in
theorem swap_good (p : Equiv.Perm X) (x y z : X) (newX : x∈allow (p y)) (newY : y∈allow (p x))
    (old : z≠x → z≠y → z∈allow (p z)) : z∈allow (((Equiv.swap x y).trans p) z) := by
  by_cases a : z=x
  · subst z; simpa using newX
  by_cases b : z=y
  · subst z; simpa using newY
  simpa [Equiv.swap_apply_of_ne_of_ne a b] using old a b
theorem seed (s h : ℕ) (positive : 0<s) (legalBlock : ∀ a y, y∈allow a → block y=block a)
    (room : ∀ x c, block x=block c → s+h+(holes block allow x).card ≤ (allow c).card) :
    ∃ p : Equiv.Perm X, ∀ x, x∈allow (p x) := by
  classical
  have construct (T : Finset X) :
      ∃ p : Equiv.Perm X, (∀ z, block (p z)=block z) ∧ ∀ z∈T, z∈allow (p z) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _,fun _ => rfl,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨p,keeps,good⟩ := ih
      have many := enough block allow s h p ∅ x (p x) legalBlock keeps (keeps x).symm
        (by simp) (room x (p x) (keeps x).symm)
      obtain ⟨y,hy⟩ := card_pos.mp (positive.trans_le many)
      obtain ⟨inRows,yes⟩ := mem_filter.mp hy
      have yGood := (mem_sdiff.mp inRows).1
      have eq := (legalBlock _ y yGood).trans (keeps x)
      refine ⟨(Equiv.swap x y).trans p,swap_keeps block p x y eq.symm keeps,?_⟩
      intro z hz
      exact swap_good allow p x y z yes yGood (fun ne _ => good z ((mem_insert.mp hz).resolve_left ne))
  obtain ⟨p,_,good⟩ := construct univ
  exact ⟨p,fun x => good x (mem_univ _)⟩
end MolloyReed.RestrictedSwitching
end
section
namespace MolloyReed.SwitchWeights
open Finset Avoidance
variable {X J : Type*} [Fintype X] [DecidableEq X] [DecidableEq J]
omit [DecidableEq J] in
private theorem mem_remaining (events : J → Finset X) {s : Finset J} {x : X} :
    x ∈ remaining events s ↔ ∀ j ∈ s, x ∉ events j := by classical simp [remaining]
omit [DecidableEq J] in
private theorem anti (events : J → Finset X) {s t : Finset J} (h : s ⊆ t) :
    remaining events t ⊆ remaining events s := by
  intro x hx
  exact (mem_remaining events).mpr (fun j hj => (mem_remaining events).mp hx j (h hj))
private theorem cover (events : J → Finset X) (s d : Finset J) :
    (remaining events (s \ d)).card ≤ (remaining events s).card +
      ∑ j ∈ s ∩ d, (remaining events (s \ d) ∩ events j).card := by
  classical
  let t := remaining events (s \ d)
  have hsub : t ⊆ remaining events s ∪ (s ∩ d).biUnion (fun j => t ∩ events j) := by
    intro x hx
    by_cases h : x ∈ remaining events s
    · exact mem_union_left _ h
    · rw [mem_remaining] at h
      push Not at h
      obtain ⟨j,hj,hbad⟩ := h
      have hd : j ∈ d := by
        by_contra hn
        exact (mem_remaining events).mp hx j (mem_sdiff.mpr ⟨hj,hn⟩) hbad
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hj,hd⟩,mem_inter.mpr ⟨hx,hbad⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
theorem exists_avoiding (events : J → Finset X) (near : J → Finset J) (a : J → ℕ) (M : ℕ)
    (positiveM : 0 < M)
    (nonempty : 0 < Fintype.card X)
    (rare : ∀ i, 2 * a i < M)
    (load : ∀ i, 4 * (∑ j ∈ near i, a j) ≤ M)
    (negative : ∀ i t, i ∉ t → Disjoint t (near i) →
      (remaining events t ∩ events i).card * M ≤
        a i * (remaining events t).card)
    (allEvents : Finset J) : (remaining events allEvents).Nonempty := by
  classical
  let count (s : Finset J) := (remaining events s).card
  let hit (s : Finset J) (i : J) := (remaining events s ∩ events i).card
  have estimate (s : Finset J) : ∀ i ∉ s, hit s i * M ≤ 2 * a i * count s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i hi
      let n := s \ near i
      let d := s ∩ near i
      have ns : n ⊆ s := sdiff_subset
      have disj : Disjoint n (near i) := disjoint_sdiff_self_left
      have hn := negative i n (fun he => hi (ns he)) disj
      change hit n i * M ≤ a i * count n at hn
      have hncount : count n ≤ 2 * count s := by
        by_cases he : n = s
        · rw [he]; omega
        have hproper : n ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨ns,he⟩
        have hsum : (∑ j ∈ d, hit n j) * M ≤ (∑ j ∈ d, a j) * count n * 2 := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j hj
          have hjn : j ∉ n := fun hmem => (mem_sdiff.mp hmem).2 (mem_inter.mp hj).2
          calc hit n j * M ≤ 2 * a j * count n := ih n hproper j hjn
               _ = _ := by ac_rfl
        have hbudget : 4 * (∑ j ∈ d, a j) ≤ M := by
          refine le_trans (Nat.mul_le_mul_left 4 ?_) (load i)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_inter.mp hj).2) (by intros; omega)
        have htotal := Nat.mul_le_mul_right M (cover events s (near i))
        change count n * M ≤ (count s + ∑ j ∈ d, hit n j) * M at htotal
        rw [Nat.add_mul] at htotal
        have hbig := Nat.mul_le_mul_right 2 (htotal.trans (Nat.add_le_add_left hsum _))
        rw [Nat.add_mul] at hbig
        have hsmall : (∑ j ∈ d, a j) * count n * 2 * 2 ≤ count n * M := by
          calc _ = count n * (4 * ∑ j ∈ d, a j) := by rw [show (4 : ℕ) = 2 * 2 by decide]; ac_rfl
               _ ≤ _ := Nat.mul_le_mul_left _ hbudget
        have hcancel : count n * M ≤ count s * M * 2 := by omega
        exact Nat.le_of_mul_le_mul_right (c := M) (calc
          count n * M ≤ count s * M * 2 := hcancel
          _ = 2 * count s * M := by ac_rfl) positiveM
      have hmon : hit s i ≤ hit n i := card_le_card (inter_subset_inter (anti events ns) (fun _ h => h))
      calc hit s i * M ≤ hit n i * M := Nat.mul_le_mul_right _ hmon
           _ ≤ a i * count n := hn
           _ ≤ a i * (2 * count s) := Nat.mul_le_mul_left _ hncount
           _ = _ := by ac_rfl
  have positive (s : Finset J) : 0 < count s := by
    induction s using Finset.induction_on with
    | empty => simpa [count, remaining] using nonempty
    | @insert i s hi ih =>
      have h := estimate s i hi
      have strict : hit s i < count s := by
        by_contra bad
        have weak := Nat.mul_le_mul_right M (Nat.le_of_not_gt bad)
        have no := Nat.mul_lt_mul_of_pos_right (rare i) ih
        change 2 * a i * count s < M * count s at no
        rw [Nat.mul_comm M] at no
        omega
      have diff : remaining events (insert i s) = remaining events s \ (remaining events s ∩ events i) := by
        ext x
        simp only [mem_remaining, mem_sdiff, mem_inter, Finset.forall_mem_insert]
        tauto
      change 0 < (remaining events (insert i s)).card
      rw [diff, card_sdiff_of_subset inter_subset_left]
      exact Nat.sub_pos_of_lt strict
  exact card_pos.mp (positive allEvents)
end MolloyReed.SwitchWeights
end
section
namespace MolloyReed.RestrictedSwitching
open Finset
open scoped Classical
variable {X I J : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]
variable (block : X → I) (allow : X → Finset X)
abbrev Sample := {p : Equiv.Perm X // ∀ x, x∈allow (p x)}
private noncomputable def stage (S : Finset (Sample allow)) (F : Finset X) (c : X → X) :=
  S.filter (fun p => ∀ x∈F, p.val x=c x)
private theorem release (s h : ℕ) (S : Finset (Sample allow)) (F : Finset X) (c : X → X) (x : X)
    (legalBlock : ∀ a y, y∈allow a → block y=block a)
    (room : ∀ z a, block z=block a → s+h+(holes block allow z).card ≤ (allow a).card)
    (cap : F.card≤h) (xF : x∉F)
    (stable : ∀ (p q : Sample allow) y, p∈S → p.val x=c x → q.val=(Equiv.swap x y).trans p.val → q∈S) :
    (stage allow S (insert x F) c).card*s ≤ (stage allow S F c).card := by
  classical
  let A := stage allow S (insert x F) c
  let B := stage allow S F c
  have pick (p : A) : Fin s ↪ donors allow p.val.val F x (p.val.val x) := by
    have keeps (z : X) := (legalBlock _ z (p.val.property z)).symm
    have many := enough block allow s h p.val.val F x (p.val.val x) legalBlock keeps (keeps x).symm cap
      (room x (p.val.val x) (keeps x).symm)
    exact (Fin.castLEEmb (by simpa using many)).trans (Fintype.equivFin _).symm.toEmbedding
  let y (p : A) (i : Fin s) := (pick p i).val
  have eligible (p : A) (i : Fin s) := (pick p i).property
  have pin (p : A) := (mem_filter.mp p.property).2 x (mem_insert_self ..)
  let result (p : A) (i : Fin s) : B := by
    have ok := (mem_filter.mp (eligible p i)).2
    have yy := (mem_sdiff.mp (mem_filter.mp (eligible p i)).1).1
    have out : y p i ∉ F := (mem_sdiff.mp (mem_filter.mp (eligible p i)).1).2
    let q : Sample allow := ⟨(Equiv.swap x (y p i)).trans p.val.val,
      fun z => swap_good allow _ x _ z ok yy (fun _ _ => p.val.property z)⟩
    refine ⟨q,mem_filter.mpr ⟨stable _ q _ (mem_filter.mp p.property).1 (pin p) rfl,?_⟩⟩
    intro z hz
    have zx : z≠x := fun eq => xF (eq ▸ hz)
    have zy : z≠y p i := fun eq => out (eq ▸ hz)
    simpa [q,Equiv.swap_apply_of_ne_of_ne zx zy] using (mem_filter.mp p.property).2 z (mem_insert_of_mem hz)
  have swapped (p : A) (i : Fin s) : (result p i).val.val=(Equiv.swap x (y p i)).trans p.val.val := rfl
  have image (p : A) (i : Fin s) : (result p i).val.val (y p i)=c x := by rw [swapped]; simpa using pin p
  let f (z : A × Fin s) := result z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨p,i⟩ ⟨q,j⟩ same
    have eq : (result p i).val.val=(result q j).val.val := congrArg (fun z : B => z.val.val) same
    have donorsEq : y p i=y q j := (result p i).val.val.injective (by rw [image,eq,image])
    have peq : p=q := by
      apply Subtype.ext
      apply Subtype.ext
      ext z
      have atZ := DFunLike.congr_fun eq ((Equiv.swap x (y p i)) z)
      rw [swapped,swapped,←donorsEq] at atZ
      simpa using atZ
    subst q
    exact Prod.ext rfl ((pick p).injective (Subtype.ext donorsEq))
  simpa [A,B] using Fintype.card_le_of_injective f inj
variable (dom : J → Finset X) (lab : J → X → X)
private noncomputable def events (j : J) : Finset (Sample allow) :=
  univ.filter (fun p => ∀ x∈dom j, p.val x=lab j x)
theorem conditional [DecidableEq J] (s h : ℕ) (legalBlock : ∀ a y, y∈allow a → block y=block a)
    (room : ∀ x c, block x=block c → s+h+(holes block allow x).card ≤ (allow c).card)
    (e : J) (T : Finset J) (bound : (dom e).card≤h)
    (apart : ∀ f∈T, ∀ x∈dom e, ∀ y∈dom f, x≠y ∧ lab e x≠lab f y) :
    let E := events allow dom lab
    (Avoidance.remaining E T ∩ E e).card*s^(dom e).card ≤ (Avoidance.remaining E T).card := by
  classical
  let E := events allow dom lab
  let S := Avoidance.remaining E T
  have invariant (x : X) (xe : x∈dom e) (p q : Sample allow) (donor : X) (hp : p∈S)
      (pin : p.val x=lab e x) (sw : q.val=(Equiv.swap x donor).trans p.val) : q∈S := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj hit
    apply (mem_filter.mp hp).2 j hj
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z hz
    have knew := (mem_filter.mp hit).2 z hz
    obtain ⟨nx,nc⟩ := apart j hj x xe z hz
    have nd : z≠donor := by
      rintro rfl
      apply nc
      rw [←knew,sw]
      simpa using pin.symm
    rwa [sw,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne nx.symm nd] at knew
  have lift (F : Finset X) (sub : F⊆dom e) :
      (stage allow S F (lab e)).card*s^F.card ≤ S.card := by
    induction F using Finset.induction_on with
    | empty => simp [stage]
    | @insert x F xF ih =>
      have inF := (insert_subset_iff.mp sub).2
      have xe := (insert_subset_iff.mp sub).1
      have one := release block allow s h S F (lab e) x legalBlock room ((card_le_card inF).trans bound) xF (invariant x xe)
      rw [card_insert_of_notMem xF,pow_succ',←Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ one).trans (ih inF)
  have eq : S ∩ E e = stage allow S (dom e) (lab e) := by ext p; simp [stage,E,events]
  change (S ∩ E e).card * _ ≤ S.card
  rw [eq]
  exact lift _ (fun _ hh => hh)
theorem avoid [Fintype J] (near : J → Finset J) (s h : ℕ)
    (positive : 0<s) (legalBlock : ∀ a y, y∈allow a → block y=block a)
    (room : ∀ x c, block x=block c → s+h+(holes block allow x).card ≤ (allow c).card)
    (bound : ∀ e,(dom e).card≤h)
    (apart : ∀ e f, f∉near e → ∀ x∈dom e, ∀ y∈dom f, x≠y ∧ lab e x≠lab f y)
    (rare : ∀ e, 2 * s ^ (h - (dom e).card) < s ^ h)
    (budget : ∀ e, 4 * (∑ j ∈ near e, s ^ (h - (dom j).card)) ≤ s ^ h) :
    ∃ p : Equiv.Perm X, (∀ x,x∈allow (p x)) ∧ ∀ e, ¬∀ x∈dom e,p x=lab e x := by
  classical
  obtain ⟨p,hp⟩ := seed block allow s h positive legalBlock room
  have : Nonempty (Sample allow) := ⟨⟨p,hp⟩⟩
  let E := events allow dom lab
  have neg (e : J) (T : Finset J) (_ : e∉T) (dis : Disjoint T (near e)) :
      (Avoidance.remaining E T ∩ E e).card*s^h ≤ s^(h-(dom e).card)*(Avoidance.remaining E T).card := by
    obtain a := conditional block allow dom lab s h legalBlock room e T (bound e)
      (fun f hf => apart e f (disjoint_left.mp dis hf))
    change (Avoidance.remaining E T ∩ E e).card*s^(dom e).card ≤ (Avoidance.remaining E T).card at a
    calc _ = ((Avoidance.remaining E T ∩ E e).card*s^(dom e).card)*s^(h-(dom e).card) := by
                rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (bound e)]
         _ ≤ (Avoidance.remaining E T).card*s^(h-(dom e).card) := Nat.mul_le_mul_right _ a
         _ = _ := Nat.mul_comm ..
  obtain ⟨q,hq⟩ := SwitchWeights.exists_avoiding E near _ (s^h) (pow_pos positive _) Fintype.card_pos
    rare budget neg univ
  refine ⟨q.val,q.property,?_⟩
  intro e yes
  have avoidAll : ∀ j, q∉E j := by simpa [Avoidance.remaining] using hq
  exact avoidAll e (by simpa [E,events] using yes)
end MolloyReed.RestrictedSwitching
end
section
namespace MolloyReed.DecodedLayout
open Finset
open scoped Classical
variable {X I T : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [Fintype T] [DecidableEq T]
variable {k : ℕ} (group : X → I) (N : T → Finset X) (label : X → T → X)
variable (E : X → Finset X) (decode : X → X → Fin k)
abbrev Star (h : ℕ) := {e : T × Finset X // e.2 ∈ (N e.1).powersetCard h}
abbrev Pair := {z : (X × X) × Fin k // z.1.2∈E z.1.1 ∧
  ∀ x∈({z.1.1,z.1.2}:Finset X), ∃ a,group a=group x ∧ decode x a=z.2}
noncomputable def token (x : X) (c : Fin k) : X :=
  if has : ∃ a,group a=group x ∧ decode x a=c then has.choose else x
omit [DecidableEq X] in
theorem token_spec (x : X) (c : Fin k) (has : ∃ a,group a=group x ∧ decode x a=c) :
    group (token group decode x c)=group x ∧ decode x (token group decode x c)=c := by
  classical
  simpa [token,has] using has.choose_spec
noncomputable def meetStar (x a : X) (h : ℕ) :=
  univ.filter (fun z : Star N h => ∃ y∈z.val.2,x=y ∨ a=label y z.val.1)
noncomputable def meetPair (x a : X) :=
  univ.filter (fun z : Pair group E decode => ∃ y∈({z.val.1.1,z.val.1.2}:Finset X),
    x=y ∨ a=token group decode y z.val.2)
private def starsAt (y : X) (t : T) (h : ℕ) :=
  (((N t).powersetCard h).filter (fun S => y∈S)).image (Prod.mk t)
omit [Fintype X] [Fintype T] in
private theorem starsAt_le (y : X) (t : T) (h : ℕ) (bound : (N t).card≤k) :
    (starsAt N y t h).card≤k.choose (h-1) := by
  apply card_image_le.trans
  have b := card_le_card_of_injOn (s:=((N t).powersetCard h).filter (fun S => y∈S))
    (t:=(N t).powersetCard (h-1)) (fun S => S.erase y) (by
      intro S hS
      obtain ⟨inc,hy⟩ := mem_filter.mp hS
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp inc
      exact mem_powersetCard.mpr ⟨(erase_subset ..).trans sub,by rw [card_erase_of_mem hy,sz]⟩)
    (by intro a ha b hb eq; simpa [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2] using congrArg (insert y) eq)
  exact b.trans ((card_powersetCard ..).le.trans (Nat.choose_le_choose _ bound))
theorem star_count (x a : X) (h : ℕ)
    (size : ∀ i,(univ.filter (fun z : X => group z=i)).card≤k)
    (cap : ∀ t,(N t).card≤k) (view : ∀ y,(univ.filter (fun t => y∈N t)).card≤k)
    (owner : ∀ y t,y∈N t → group (label y t)=group y)
    (inj : ∀ y t u,y∈N t → y∈N u → label y t=label y u → t=u) :
    (meetStar N label x a h).card ≤ 2*k*k.choose (h-1) := by
  classical
  let obs (y : X) := univ.filter (fun t => y∈N t)
  let hit (y : X) := (obs y).filter (fun t => label y t=a)
  let B := univ.filter (fun y : X => group y=group a)
  let allAt (y : X) (S : Finset T) := S.biUnion (fun t => starsAt N y t h)
  let pos := k.choose (h-1)
  have bound (y : X) (S : Finset T) : (allAt y S).card≤S.card*pos :=
    card_biUnion_le_card_mul S _ pos (fun t _ => starsAt_le N y t h (cap t))
  have one (y : X) : (hit y).card≤1 := card_le_one.mpr (by
    intro t ht u hu
    obtain ⟨o,eq⟩ := mem_filter.mp ht
    obtain ⟨v,f⟩ := mem_filter.mp hu
    exact inj y t u (mem_filter.mp o).2 (mem_filter.mp v).2 (eq.trans f.symm))
  let J := allAt x (obs x) ∪ B.biUnion (fun y => allAt y (hit y))
  have counted : (meetStar N label x a h).card ≤ J.card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro z hz
    obtain ⟨y,hy,met⟩ := (mem_filter.mp hz).2
    have watched := (mem_powersetCard.mp z.property).1 hy
    have present : z.val ∈ starsAt N y z.val.1 h :=
      mem_image.mpr ⟨z.val.2,mem_filter.mpr ⟨z.property,hy⟩,rfl⟩
    have o : z.val.1∈obs y := mem_filter.mpr ⟨mem_univ _,watched⟩
    rcases met with rfl|eq
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,o,present⟩)
    · have bg : y∈B := mem_filter.mpr ⟨mem_univ _,(owner y _ watched).symm.trans (congrArg group eq.symm)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,bg,mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨o,eq.symm⟩,present⟩⟩)
  have left := (bound x (obs x)).trans (Nat.mul_le_mul_right pos (view x))
  have right := card_biUnion_le_card_mul B (fun y => allAt y (hit y)) pos
    (fun y _ => (bound y (hit y)).trans (by simpa using Nat.mul_le_mul_right pos (one y)))
  exact counted.trans ((card_union_le ..).trans (by
    have rb := right.trans (Nat.mul_le_mul_right pos (size (group a)))
    change _ ≤ 2*k*pos
    nlinarith only [left,rb]))
private def incident (x : X) := (E x).image (Prod.mk x) ∪ (E x).image (fun y => (y,x))
omit [Fintype X] in
private theorem incident_le (x : X) : (incident E x).card ≤ 2*(E x).card :=
  (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (by ring))
theorem pair_count (x a : X) (m : ℕ)
    (size : ∀ i,(univ.filter (fun z : X => group z=i)).card≤k)
    (sym : ∀ y z,z∈E y → y∈E z) (cap : ∀ y,(E y).card ≤ m) :
    (meetPair group E decode x a).card ≤ 4*k*m := by
  classical
  let B := univ.filter (fun y : X => group y=group a)
  let J := ((incident E x) ×ˢ (univ : Finset (Fin k))) ∪
    B.biUnion (fun y => (incident E y).image (fun e => (e,decode y a)))
  have count : (meetPair group E decode x a).card ≤ J.card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro z hz
    obtain ⟨y,hy,met⟩ := (mem_filter.mp hz).2
    have hits : z.val.1∈incident E y := by
      rcases (show y=z.val.1.1 ∨ y=z.val.1.2 by simpa using hy) with rfl|rfl
      · exact mem_union_left _ (mem_image.mpr ⟨_,z.property.1,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,sym _ _ z.property.1,rfl⟩)
    rcases met with rfl|eq
    · exact mem_union_left _ (mem_product.mpr ⟨hits,mem_univ _⟩)
    · have ok := token_spec group decode y z.val.2 (z.property.2 y hy)
      rw [←eq] at ok
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,ok.1.symm⟩,
        mem_image.mpr ⟨_,hits,Prod.ext rfl ok.2⟩⟩)
  have inc (v : X) := (incident_le E v).trans (Nat.mul_le_mul_left 2 (cap v))
  have right := card_biUnion_le_card_mul B (fun y => (incident E y).image (fun e => (e,decode y a))) (2*m)
    (fun y _ => card_image_le.trans (inc y))
  apply count.trans (le_trans (card_union_le ..) ?_)
  rw [card_product,card_univ,Fintype.card_fin]
  have l := Nat.mul_le_mul_right k (inc x)
  have r := right.trans (Nat.mul_le_mul_right (2*m) (size (group a)))
  nlinarith only [l,r]
end MolloyReed.DecodedLayout
end
section
namespace MolloyReed.DecodedLayout
open Finset
open scoped Classical
variable {X I T : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [Fintype T] [DecidableEq T]
variable {k : ℕ} (group : X → I) (E : X → Finset X) (decode : X → X → Fin k)
variable (N : T → Finset X) (label : X → T → X)
abbrev Event (h : ℕ) := Star N h ⊕ Pair group E decode
def domain {h : ℕ} (z : Event group E decode N h) : Finset X :=
  z.elim (fun v => v.val.2) (fun v => {v.val.1.1,v.val.1.2})
noncomputable def valueAt {h : ℕ} (z : Event group E decode N h) (x : X) : X :=
  z.elim (fun v => label x v.val.1) (fun v => token group decode x v.val.2)
noncomputable def nextTo {h : ℕ} (z : Event group E decode N h) : Finset (Event group E decode N h) :=
  let D := domain group E decode N z
  let f := valueAt group E decode N label z
  (D.biUnion (fun x => meetStar N label x (f x) h)).disjSum
    (D.biUnion (fun x => meetPair group E decode x (f x)))
theorem apart {h : ℕ} (e f : Event group E decode N h)
    (off : f∉nextTo group E decode N label e) :
    ∀ x∈domain group E decode N e,∀ y∈domain group E decode N f,
      x≠y ∧ valueAt group E decode N label e x ≠ valueAt group E decode N label f y := by
  intro x hx y hy
  by_contra! h
  have met : x=y ∨ valueAt group E decode N label e x=valueAt group E decode N label f y := by tauto
  apply off
  cases f with
  | inl z => exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨mem_univ _,y,hy,met⟩⟩)
  | inr z => exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨mem_univ _,y,hy,met⟩⟩)
theorem power_budget {s h a m : ℕ} (ap : 0<a) (hh : 3≤h) (hs : h ≤ s)
    (scale : k≤a*s) (factor : 8*h*a^h≤(h-1).factorial) (small : 16*h*k*m ≤ s^2)
    (size : ∀ i,(univ.filter (fun z : X => group z=i)).card≤k)
    (cap : ∀ t,(N t).card≤k) (view : ∀ y,(univ.filter (fun t => y∈N t)).card≤k)
    (owner : ∀ y t,y∈N t → group (label y t)=group y)
    (inj : ∀ y t u,y∈N t → y∈N u → label y t=label y u → t=u)
    (sym : ∀ y z,z∈E y → y∈E z) (sep : ∀ x y,y∈E x → group x≠group y)
    (degree : ∀ y,(E y).card ≤ m) :
    let D := domain group E decode N (h:=h)
    let near := nextTo group E decode N label (h:=h)
    (∀ e,(D e).card≤h) ∧ (∀ e,2*(2*s)^(h-(D e).card)<(2*s)^h) ∧
      ∀ e,4*(∑ j∈near e,(2*s)^(h-(D j).card))≤(2*s)^h := by
  classical
  intro D near
  have star (z : Star N h) : (D (.inl z)).card=h := (mem_powersetCard.mp z.property).2
  have pair (z : Pair group E decode) : (D (.inr z)).card=2 := by
    exact card_pair (fun e => sep _ _ z.property.1 (congrArg group e))
  have cardSize (e : Event group E decode N h) : 0<(D e).card ∧ (D e).card≤h := by
    cases e with
    | inl z => rw [star]; omega
    | inr z => rw [pair]; omega
  have sp : 0<s := by omega
  refine ⟨fun e => (cardSize e).2,?_,?_⟩
  · intro e
    have sz := cardSize e
    have eq : h=(h-(D e).card)+(D e).card := by omega
    have hp := Nat.le_self_pow (a:=2*s) (Nat.ne_of_gt sz.1)
    calc 2*(2*s)^(h-(D e).card) < (2*s)^(D e).card*(2*s)^(h-(D e).card) :=
           Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
         _ = (2*s)^h := by rw [←pow_add]; congr 1; omega
  · intro e
    let d := D e
    let f := valueAt group E decode N label e
    let S := d.biUnion (fun x => meetStar N label x (f x) h)
    let P := d.biUnion (fun x => meetPair group E decode x (f x))
    have sc := (card_biUnion_le_card_mul d _ _ (fun x _ => star_count group N label x (f x) h size cap view owner inj)).trans
      (Nat.mul_le_mul_right _ (cardSize e).2)
    have pc := (card_biUnion_le_card_mul d _ _ (fun x _ => pair_count group E decode x (f x) m size sym degree)).trans
      (Nat.mul_le_mul_right _ (cardSize e).2)
    have payS : 4*S.card ≤ s^h := CliquePermutationTable.neighbor_budget ap (by omega) scale factor sc
    have payP : 4*P.card ≤ s^2 := (Nat.mul_le_mul_left 4 pc).trans (by nlinarith only [small])
    have split : (∑ j∈near e,(2*s)^(h-(D j).card)) = S.card+P.card*(2*s)^(h-2) := by
      change (∑ j∈S.disjSum P,_) = _
      rw [sum_disjSum]
      simp [star,pair]
    rw [split,Nat.mul_add]
    have first : 2*(4*S.card)≤(2*s)^h := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow (by omega : h≠0) 2) payS
    have second : 2*(4*(P.card*(2*s)^(h-2)))≤(2*s)^h := by
      have enough : 2*(4*P.card)≤(2*s)^2 := by nlinarith only [payP]
      calc _ = (2*(4*P.card))*(2*s)^(h-2) := by ring
           _ ≤ (2*s)^2*(2*s)^(h-2) := Nat.mul_le_mul_right _ enough
           _ = _ := by rw [←pow_add]; congr 1; omega
    omega
end MolloyReed.DecodedLayout
end
section
namespace MolloyReed.DecodedLayout
open Finset
open scoped Classical
universe u v w
theorem choose (Q : ℕ) (Qp : 0<Q) : ∃ K H A : ℕ, 0<A ∧
    ∀ {X : Type u} {I : Type v} {T : Type w} [Fintype X] [DecidableEq X] [DecidableEq I] [Fintype T] [DecidableEq T]
      {k : ℕ} (group : X → I) (allow : X → Finset X) (decode : X → X → Fin k) (E : X → Finset X)
      (N : T → Finset X) (need : X → T → Fin k), K≤k →
      (∀ i,(univ.filter (fun z : X => group z=i)).card≤k) →
      (∀ a x,x∈allow a → group x=group a) →
      (∀ x a,group x=group a → k/Q+(RestrictedSwitching.holes group allow x).card≤(allow a).card) →
      (∀ x a b,group a=group x → group b=group x → decode x a=decode x b → a=b) →
      (∀ x y,y∈E x → x∈E y) → (∀ x y,y∈E x → group x≠group y) →
      (∀ x,A*(E x).card≤k) → (∀ t,(N t).card≤k) →
      (∀ x t u,x∈N t → x∈N u → need x t=need x u → t=u) →
      ∃ p : Equiv.Perm X, (∀ x,x∈allow (p x)) ∧ (∀ x y,y∈E x → decode x (p x)≠decode y (p y)) ∧
        ∀ t,((N t).filter (fun x => decode x (p x)=need x t)).card≤H := by
  classical
  let a := 8*Q
  have ap : 0<a := by dsimp [a]; omega
  obtain ⟨h,hh,factor⟩ := CliquePermutationTable.pressure a
  let A := 16*h*a*a
  have apos : 0<A := by dsimp [A]; positivity
  refine ⟨h*(4*Q),h,A,apos,?_⟩
  intro X I T _ _ _ _ _ k group allow decode E N need large size legal room inj sym sep degree cap proper
  let s := k/(4*Q)
  have dp : 0<4*Q := by omega
  have hs : h ≤ s := (Nat.le_div_iff_mul_le dp).mpr large
  have floor := Nat.div_mul_le_self k (4*Q)
  change s*(4*Q)≤k at floor
  have bound : 2*s+h≤k/Q := (Nat.le_div_iff_mul_le Qp).mpr (calc
    _ ≤ (2*s+s)*Q := Nat.mul_le_mul_right _ (by omega)
    _ ≤ s*(4*Q) := by nlinarith
    _ ≤ k := floor)
  have scale : k≤a*s := calc
    k ≤ (4*Q)*(s+1) := (Nat.lt_mul_div_succ k dp).le
    _ ≤ (4*Q)*(s+s) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by dsimp [a]; ring
  let m := k/A
  have dm (x : X) : (E x).card ≤ m := (Nat.le_div_iff_mul_le apos).mpr
    (by simpa only [Nat.mul_comm] using degree x)
  have small : 16*h*k*m ≤ s^2 := by
    have low := Nat.div_mul_le_self k A
    change m*A≤k at low
    apply Nat.le_of_mul_le_mul_left (c:=a*a) _ (Nat.mul_pos ap ap)
    calc a*a*(16*h*k*m) = (m*A)*k := by dsimp [A]; ring
         _ ≤ k*k := Nat.mul_le_mul_right _ low
         _ ≤ (a*s)*(a*s) := Nat.mul_le_mul scale scale
         _ = _ := by ring
  let seen (t : T) := (N t).filter (fun x => ∃ c,group c=group x ∧ decode x c=need x t)
  let want (x : X) (t : T) := token group decode x (need x t)
  have read (x : X) (t : T) (hx : x∈seen t) : group (want x t)=group x ∧ decode x (want x t)=need x t :=
    token_spec group decode x (need x t) (mem_filter.mp hx).2
  have watch (x : X) : (univ.filter (fun t => x∈seen t)).card≤k := by
    have cnt := card_le_card_of_injOn (s:=univ.filter (fun t => x∈seen t)) (t:=(univ : Finset (Fin k)))
      (need x) (fun _ _ => mem_univ _) (fun t ht u hu val =>
        proper x t u (mem_filter.mp (mem_filter.mp ht).2).1 (mem_filter.mp (mem_filter.mp hu).2).1 val)
    simpa using cnt
  have wi (x : X) (t u : T) (xt : x∈seen t) (xu : x∈seen u) (eq : want x t=want x u) : t=u :=
    proper x t u (mem_filter.mp xt).1 (mem_filter.mp xu).1
      ((read x t xt).2.symm.trans ((congrArg (decode x) eq).trans (read x u xu).2))
  obtain ⟨arity,rare,budget⟩ := power_budget group E decode seen want ap hh hs scale factor small size
    (fun t => (card_filter_le ..).trans (cap t)) watch (fun x t hx => (read x t hx).1) wi sym sep dm
  obtain ⟨p,allowed,avoid⟩ := RestrictedSwitching.avoid group allow (domain group E decode seen (h:=h))
    (valueAt group E decode seen want) (nextTo group E decode seen want) (2*s) h (by omega) legal
    (fun x c eq => (Nat.add_le_add_right bound _).trans (room x c eq)) arity (apart group E decode seen want) rare budget
  have stays (x : X) := (legal _ _ (allowed x)).symm
  refine ⟨p,allowed,?_,?_⟩
  · intro x y xy same
    have both : ∀ z∈({x,y}:Finset X),∃ b,group b=group z ∧ decode z b=decode x (p x) := by
      intro z hz
      rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl
      · exact ⟨_,stays _,rfl⟩
      · exact ⟨_,stays _,same.symm⟩
    let bad : Pair group E decode := ⟨((x,y),decode x (p x)),xy,both⟩
    apply avoid (.inr bad)
    intro z hz
    have hit := token_spec group decode z _ (both z hz)
    change p z=token group decode z (decode x (p x))
    apply inj z _ _ (stays z) hit.1
    rw [hit.2]
    rcases (show z=x ∨ z=y by simpa [bad,domain] using hz) with rfl|rfl
    · rfl
    · exact same.symm
  · intro t
    by_contra! excess
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq excess.le
    have reads (x : X) (hx : x∈S) := (mem_filter.mp (sub hx)).2
    have inS : S ⊆ seen t := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (sub hx)).1,p x,stays x,reads x hx⟩
    let bad : Star seen h := ⟨(t,S),mem_powersetCard.mpr ⟨inS,sz⟩⟩
    apply avoid (.inl bad)
    intro x hx
    have r := read x t (inS hx)
    exact inj _ _ _ (stays x) r.1 ((reads x hx).trans r.2.symm)
end MolloyReed.DecodedLayout
end
section
namespace MolloyReed.PrivateBinPacking
open Finset
open scoped Classical
variable {X C : Type*} [DecidableEq X] [DecidableEq C]
variable (support : C → Finset X)
def cover (B : Finset C) := B.biUnion support
omit [DecidableEq C] in
private theorem overlap {J : Type*} [DecidableEq J] (T : Finset C) (B : J → Finset C)
    (sub : ∀ j, B j ⊆ T) (apart : ∀ j k, j≠k → Disjoint (B j) (B k))
    (u : ℕ) (cap : ∀ x, (T.filter (fun a => x∈support a)).card ≤ u)
    (A : Finset J) (x : X) : (A.filter (fun j => x∈cover support (B j))).card ≤ u := by
  let S := A.filter (fun j => x∈cover support (B j))
  let P := T.filter (fun a => x∈support a)
  have pick (j : S) : ∃ a∈B j.val, x∈support a := mem_biUnion.mp (mem_filter.mp j.property).2
  choose a bin has using pick
  let f (j : S) : P := ⟨a j,mem_filter.mpr ⟨sub _ (bin j),has j⟩⟩
  have inj : Function.Injective f := by
    intro j k eq
    by_contra ne
    have d := apart j.val k.val (fun same => ne (Subtype.ext same))
    have same : a j=a k := congrArg Subtype.val eq
    exact disjoint_left.mp d (bin j) (same.symm ▸ bin k)
  exact (show S.card ≤ P.card by simpa using Fintype.card_le_of_injective f inj).trans (cap x)
private theorem choose_bin {J : Type*} [DecidableEq J] (A : Finset J) (Y : Finset X)
    (U : J → Finset X) (u : ℕ) (many : 2*u < A.card)
    (cap : ∀ x, (A.filter (fun j => x∈U j)).card ≤ u) :
    ∃ j∈A, 2*(Y∩U j).card ≤ Y.card := by
  have trans := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=A) (t:=Y) (fun j x => x∈U j)
  change (∑ j∈A,(Y.filter (fun x => x∈U j)).card) = ∑ x∈Y,(A.filter (fun j => x∈U j)).card at trans
  have eq (j : J) : Y.filter (fun x => x∈U j) = Y∩U j := by ext x; simp
  simp_rw [eq] at trans
  have bound : (∑ j∈A,(Y∩U j).card) ≤ Y.card*u := trans.le.trans (by
    simpa using sum_le_sum (s:=Y) (fun x _ => cap x))
  by_contra! h
  have ne : A.Nonempty := card_pos.mp (by omega)
  have strict := sum_lt_sum_of_nonempty ne h
  rw [←mul_sum] at strict
  simp only [sum_const,nsmul_eq_mul] at strict
  have bill := Nat.mul_le_mul_left 2 bound
  have order := Nat.mul_le_mul_right Y.card many.le
  nlinarith only [strict,bill,order]
theorem small_bins [Fintype X] (T : Finset C) (u b : ℕ)
    (scale : 16*b ≤ Fintype.card X) (bp : 0 < b)
    (degree : ∀ x, (T.filter (fun a => x∈support a)).card = u)
    (small : ∀ a∈T,(support a).card ≤ b) :
    ∃ B : Fin u → Finset C, (∀ j, B j ⊆ T) ∧ (∀ j l, j≠l → Disjoint (B j) (B l)) ∧
      ∀ j, b ≤ (cover support (B j)).card := by
  classical
  by_cases zero : u=0
  · subst u; exact ⟨fun _ => ∅,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  let J := Fin (3*u)
  let sealed (B : J → Finset C) := univ.filter (fun j => b ≤ (cover support (B j)).card)
  have grow (S : Finset C) : S ⊆ T → ∃ B : J → Finset C, (∀ j, B j ⊆ S) ∧
      (∀ j l, j≠l → Disjoint (B j) (B l)) ∧ (∀ j,(cover support (B j)).card ≤ 2*b) ∧
      (u ≤ (sealed B).card ∨ (∑ a∈S,(support a).card) ≤ 2*∑ j,(cover support (B j)).card) := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ∅,by simp,by simp,by simp [cover],Or.inr (by simp)⟩
    | @insert a S fresh ih =>
      intro hT
      obtain ⟨B,sub,apart,limit,progress⟩ := ih ((subset_insert ..).trans hT)
      by_cases endEarly : u ≤ (sealed B).card
      · exact ⟨B,fun j => (sub j).trans (subset_insert ..),apart,limit,Or.inl endEarly⟩
      have mass := progress.resolve_left endEarly
      let A := univ \ sealed B
      have spread : 2*u < A.card := by
        have split := card_sdiff_add_card_eq_card (subset_univ (sealed B))
        rw [card_univ,Fintype.card_fin] at split
        change (univ \ sealed B).card + (sealed B).card = 3*u at split
        dsimp only [A]
        omega
      obtain ⟨j,hj,gain⟩ := choose_bin A (support a) (fun j => cover support (B j)) u spread
        (fun x => overlap support T B (fun l => (sub l).trans ((subset_insert ..).trans hT)) apart
          u (fun x => (degree x).le) A x)
      have light : (cover support (B j)).card < b := by
        by_contra! no
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
      let P := Function.update B j (insert a (B j))
      have here : P j=insert a (B j) := Function.update_self ..
      have elsewhere {l : J} (ne : l≠j) : P l=B l := Function.update_of_ne ne ..
      have never (l : J) : a∉B l := fun yes => fresh (sub l yes)
      have subset (l : J) : P l ⊆ insert a S := by
        by_cases e : l=j
        · subst l; rw [here]; exact insert_subset_insert _ (sub j)
        · rw [elsewhere e]; exact (sub l).trans (subset_insert ..)
      have separated (l k : J) (diff : l≠k) : Disjoint (P l) (P k) := by
        by_cases lj : l=j <;> by_cases kj : k=j
        · exact (diff (lj.trans kj.symm)).elim
        · subst l
          rw [here,elsewhere kj,disjoint_insert_left]
          exact ⟨never k,apart _ _ diff⟩
        · subst k
          rw [here,elsewhere lj,disjoint_insert_right]
          exact ⟨never l,apart _ _ diff⟩
        · exact (elsewhere lj) ▸ (elsewhere kj) ▸ apart _ _ diff
      have newj : cover support (P j) = support a ∪ cover support (B j) := by simp [cover,here]
      have upper (l : J) : (cover support (P l)).card ≤ 2*b := by
        by_cases e : l=j
        · subst l; rw [newj]
          have n := card_union_le (support a) (cover support (B j))
          have h := small a (hT (mem_insert_self ..))
          omega
        · rw [elsewhere e]; exact limit _
      refine ⟨P,subset,separated,upper,Or.inr ?_⟩
      have rest : (∑ l∈univ.erase j,(cover support (P l)).card) =
          ∑ l∈univ.erase j,(cover support (B l)).card :=
        sum_congr rfl (fun l hl => by rw [elsewhere (mem_erase.mp hl).1])
      have pj := sum_erase_add univ (fun l => (cover support (P l)).card) (mem_univ j)
      have bj := sum_erase_add univ (fun l => (cover support (B l)).card) (mem_univ j)
      rw [rest,newj] at pj
      have paid := card_union_add_card_inter (support a) (cover support (B j))
      rw [sum_insert fresh]
      omega
  obtain ⟨B,sub,apart,limit,finished⟩ := grow T Subset.rfl
  have enough : u ≤ (sealed B).card := by
    by_contra! no
    have mass := finished.resolve_left (by omega)
    have tr := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=T) (t:=univ) (fun a x => x∈support a)
    change (∑ a∈T,(univ.filter (fun x => x∈support a)).card) = ∑ x,(T.filter (fun a => x∈support a)).card at tr
    have eq (a : C) : univ.filter (fun x => x∈support a) = support a := by ext; simp
    simp_rw [eq,degree] at tr
    simp only [sum_const,card_univ,nsmul_eq_mul] at tr
    let V := sealed B
    have cost₁ : (∑ j∈V,(cover support (B j)).card) ≤ V.card*(2*b) := by
      simpa using sum_le_sum (s:=V) (fun j _ => limit j)
    have cost₂ : (∑ j∈Vᶜ,(cover support (B j)).card) ≤ (3*u)*b := by
      have bound (j : J) (hj : j∈Vᶜ) : (cover support (B j)).card ≤ b := by
        by_contra! no
        exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,no.le⟩)
      exact (show _ ≤ Vᶜ.card*b by simpa using sum_le_sum (s:=Vᶜ) bound).trans
        (Nat.mul_le_mul_right b (by simpa [J] using card_le_univ Vᶜ))
    have sum := sum_add_sum_compl V (fun j => (cover support (B j)).card)
    have max₁ := Nat.mul_le_mul_right (2*b) (by exact no.le : V.card ≤ u)
    have min₁ := Nat.mul_le_mul_right u scale
    have pos := Nat.mul_pos bp (Nat.pos_of_ne_zero zero)
    nlinarith only [mass,tr,sum,cost₁,cost₂,max₁,min₁,pos]
  let inc : Fin u ↪ sealed B := (Fin.castLEEmb (by simpa using enough)).trans (Fintype.equivFin _).symm.toEmbedding
  exact ⟨fun j => B (inc j).val,fun _ => sub _,fun j l ne => apart _ _ (fun h => ne (inc.injective (Subtype.ext h))),
    fun j => (mem_filter.mp (inc j).property).2⟩
end MolloyReed.PrivateBinPacking
end
section
namespace MolloyReed.PrivateColorBins
open Finset
open scoped Classical
theorem exists_bins {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    (L : X → Finset C) (t : ℕ) (size : ∀ x,t ≤ (L x).card) :
    ∃ B : Fin t → Finset C, (∀ i j, i≠j → Disjoint (B i) (B j)) ∧
      ∀ j, Fintype.card X / 16 ≤ (univ.filter (fun x => ((B j) ∩ L x).Nonempty)).card := by
  classical
  let b := Fintype.card X / 16
  by_cases zero : b=0
  · refine ⟨fun _ => ∅,by simp,fun _ => ?_⟩
    change b ≤ _
    rw [zero]
    exact Nat.zero_le _
  let R (a : C) := univ.filter (fun x => a∈L x)
  let H := univ.filter (fun a => b ≤ (R a).card)
  have singleton (a : H) :
      b ≤ (univ.filter (fun x => (({a.val} : Finset C) ∩ L x).Nonempty)).card := by
    have eq : univ.filter (fun x => (({a.val} : Finset C) ∩ L x).Nonempty) = R a.val := by
      ext x
      simp only [R,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨c,hc⟩
        obtain ⟨one,rest⟩ := mem_inter.mp hc
        exact (mem_singleton.mp one) ▸ rest
      · exact fun h => ⟨a.val,mem_inter.mpr ⟨mem_singleton_self _,h⟩⟩
    rw [eq]
    exact (mem_filter.mp a.property).2
  by_cases many : t ≤ H.card
  · let f : Fin t ↪ H := (Fin.castLEEmb (by simpa using many)).trans (Fintype.equivFin _).symm.toEmbedding
    refine ⟨fun j => {(f j).val},?_,fun j => singleton (f j)⟩
    exact fun i j ne => disjoint_singleton_left.mpr (fun h => ne (f.injective (Subtype.ext (mem_singleton.mp h))))
  let u := t-H.card
  let T := univ \ H
  have room (x : X) : u ≤ (L x \ H).card := by
    have sum := card_sdiff_add_card_inter (L x) H
    have cap := card_le_card (inter_subset_right : L x ∩ H ⊆ H)
    have width := size x
    dsimp only [u]
    omega
  choose M sub count using fun x => exists_subset_card_eq (room x)
  let S (a : C) := univ.filter (fun x => a∈M x)
  have degree (x : X) : (T.filter (fun a => x∈S a)).card = u := by
    have eq : T.filter (fun a => x∈S a) = M x := by
      ext a
      constructor
      · intro aw; exact (mem_filter.mp (mem_filter.mp aw).2).2
      · intro aw
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (sub x aw)).2⟩,mem_filter.mpr ⟨mem_univ _,aw⟩⟩
    rw [eq,count]
  have small (a : C) (ha : a∈T) : (S a).card ≤ b := by
    have bound : ¬ b ≤ (R a).card := fun yes => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,yes⟩)
    have ss : S a ⊆ R a := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (sub x (mem_filter.mp hx).2)).1⟩
    exact (card_le_card ss).trans (Nat.le_of_not_ge bound)
  have scale : 16*b ≤ Fintype.card X := by simpa [b,mul_comm] using Nat.div_mul_le_self (Fintype.card X) 16
  obtain ⟨bins,toT,apart,wide⟩ := PrivateBinPacking.small_bins S T u b scale (Nat.pos_of_ne_zero zero) degree small
  let group : H ⊕ Fin u → Finset C := Sum.elim (fun a => {a.val}) bins
  have split (i j : H ⊕ Fin u) (ne : i≠j) : Disjoint (group i) (group j) := by
    rcases i with a|i <;> rcases j with c|j
    · exact disjoint_singleton_left.mpr (fun h => ne (congrArg Sum.inl (Subtype.ext (mem_singleton.mp h))))
    · exact disjoint_singleton_left.mpr (fun h => (mem_sdiff.mp (toT j h)).2 a.property)
    · exact disjoint_singleton_right.mpr (fun h => (mem_sdiff.mp (toT i h)).2 c.property)
    · exact apart i j (fun h => ne (congrArg Sum.inr h))
  have support (i : H ⊕ Fin u) : b ≤ (univ.filter (fun x => (group i ∩ L x).Nonempty)).card := by
    cases i with
    | inl a => exact singleton a
    | inr j =>
      apply (wide j).trans (card_le_card ?_)
      intro x hx
      obtain ⟨a,yes,xa⟩ := mem_biUnion.mp hx
      exact mem_filter.mpr ⟨mem_univ _,a,mem_inter.mpr ⟨yes,(mem_sdiff.mp (sub x (mem_filter.mp xa).2)).1⟩⟩
  let f : Fin t ≃ (H ⊕ Fin u) := Fintype.equivOfCardEq (by simp [u]; omega)
  exact ⟨fun j => group (f j),fun i j ne => split _ _ (fun h => ne (f.injective h)),fun j => support (f j)⟩
end MolloyReed.PrivateColorBins
end
section
namespace MolloyReed.PrivateLabelTable
open Finset
open scoped Classical
variable {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
theorem prepare (P : Finset C) (L : X → Finset C) (h : ℕ)
    (n : ℕ) (rows : Fintype.card X=n) (wide : 16≤n) (fit : P.card≤n)
    (outsideSize : ∀ x,n-P.card≤(L x \ P).card)
    (holes : ∀ x,(P \ L x).card≤h) (cols : ∀ a∈P,(univ.filter (fun x => a∉L x)).card≤n-n/16) :
    ∃ label : X → Fin n → C,
      (∀ x y i j,label x i=label y j → i=j) ∧
      (∀ x,(univ.filter (fun j => label x j∉L x)).card ≤ h+(n-P.card)) ∧
      (∀ j,n/16 ≤ (univ.filter (fun x => label x j∈L x)).card) := by
  classical
  let t := n-P.card
  let outside (x : X) := L x \ P
  obtain ⟨bins,dis,cover⟩ := PrivateColorBins.exists_bins outside t outsideSize
  let support (j : Fin t) := univ.filter (fun x => (bins j ∩ outside x).Nonempty)
  have quota (j : Fin t) : n/16≤(support j).card := rows ▸ cover j
  have representative (j : Fin t) : ∃ a,a∈bins j ∧ a∉P := by
    have k := quota j
    have pos : 0<(support j).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨a,ok⟩ := (mem_filter.mp hx).2
    exact ⟨a,(mem_inter.mp ok).1,(mem_sdiff.mp (mem_inter.mp ok).2).2⟩
  choose backup inBin notP using representative
  let value (x : X) (j : Fin t) : C := if ok : (bins j ∩ outside x).Nonempty then ok.choose else backup j
  have in_bin x j : value x j∈bins j ∧ value x j∉P := by
    by_cases ok : (bins j ∩ outside x).Nonempty
    · simp only [value,dif_pos ok]
      exact ⟨(mem_inter.mp ok.choose_spec).1,(mem_sdiff.mp (mem_inter.mp ok.choose_spec).2).2⟩
    · simpa only [value,dif_neg ok] using And.intro (inBin j) (notP j)
  let Y := (↥P ⊕ Fin t)
  let decode (x : X) (z : Y) := z.elim Subtype.val (value x)
  let f : Fin n ≃ Y := Fintype.equivOfCardEq (by simp [Y,t]; omega)
  refine ⟨fun x j => decode x (f j),?_,?_,?_⟩
  · intro x y i j eq
    change decode x (f i) = decode y (f j) at eq
    apply f.injective
    rcases u : f i with a|u₀ <;> rcases v : f j with b|v₀ <;> rw [u,v] at eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change a.val=value y v₀ at eq
      exact ((in_bin y v₀).2 (eq ▸ a.property)).elim
    · change value x u₀=b.val at eq
      exact ((in_bin x u₀).2 (eq.symm ▸ b.property)).elim
    · change value x u₀=value y v₀ at eq
      apply congrArg Sum.inr
      by_contra ne
      exact disjoint_left.mp (dis u₀ v₀ ne) (in_bin x u₀).1 (eq.symm ▸ (in_bin y v₀).1)
  · intro x
    let missed := univ.filter (fun j => decode x (f j)∉L x)
    let ordinary := missed.filter (fun j => (f j).isLeft)
    let privateCols := missed \ ordinary
    let toColor (j : Fin n) : C := decode x (f j)
    have cap₁ : ordinary.card ≤ (P \ L x).card := by
      apply card_le_card_of_injOn toColor
      · intro j hj
        obtain ⟨bad,left⟩ := mem_filter.mp hj
        have no := (mem_filter.mp bad).2
        rcases hj' : f j with a|l
        · exact mem_sdiff.mpr ⟨by simp [toColor,hj',decode],no⟩
        · simp [hj'] at left
      · intro i hi j hj eq
        have a := (mem_filter.mp hi).2
        have b := (mem_filter.mp hj).2
        rcases isI : f i with u|u <;> rcases isJ : f j with v|v <;> simp [isI,isJ] at a b
        apply f.injective
        rw [isI,isJ]
        exact congrArg Sum.inl (Subtype.ext (by simpa [toColor,decode,isI,isJ] using eq))
    have cap₂ : privateCols.card ≤ t := by
      let S : Finset (Fin n) := (univ : Finset (Fin t)).image (fun j => f.symm (.inr j))
      have sub : privateCols ⊆ S := by
        intro j hj
        obtain ⟨bad,no⟩ := mem_sdiff.mp hj
        rcases hj' : f j with a|l
        · exact (no (mem_filter.mpr ⟨bad,by simp [hj']⟩)).elim
        · exact mem_image.mpr ⟨l,mem_univ _,by rw [←hj',Equiv.symm_apply_apply]⟩
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    have split := card_sdiff_add_card_eq_card (show ordinary ⊆ missed from filter_subset ..)
    change privateCols.card+ordinary.card=missed.card at split
    change missed.card≤h+t
    have low := cap₁.trans (holes x)
    omega
  · intro j
    rcases hj : f j with a|l
    · have cover := card_filter_add_card_filter_not (s:=univ) (p:=fun x : X => a.val∈L x)
      have no := cols a.val a.property
      change n/16 ≤ (univ.filter (fun x => decode x (f j)∈L x)).card
      rw [hj]
      change n/16 ≤ (univ.filter (fun x => a.val∈L x)).card
      rw [card_univ,rows] at cover
      omega
    · apply (quota l).trans (card_le_card ?_)
      intro x hx
      have ok := (mem_filter.mp hx).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change decode x (f j)∈L x
      rw [hj]
      simp only [decode,Sum.elim_inr,value,dif_pos ok]
      exact (mem_sdiff.mp (mem_inter.mp ok.choose_spec).2).1
omit [DecidableEq X] in
theorem pad (P : Finset C) (L : X → Finset C) (h n : ℕ)
    (order : n=max (Fintype.card X) P.card) (wide : 16≤n)
    (cap : n≤Fintype.card C) (large : ∀ x,Fintype.card X≤(L x).card)
    (holes : ∀ x,(P \ L x).card≤h)
    (cols : ∀ a∈P,(univ.filter (fun x => a∉L x)).card≤n-n/16) :
    ∃ (row : X ↪ Fin n) (label : Fin n → Fin n → C) (allow : Fin n → Finset (Fin n)),
      (∀ x j,row x∈allow j ↔ label (row x) j∈L x) ∧
      (∀ x y i j,label x i=label y j → i=j) ∧
      (∀ x,(univ.filter (fun j => x∉allow j)).card ≤ h+(Fintype.card X-P.card)) ∧
      (∀ j,n/16 ≤ (allow j).card) := by
  classical
  have fit : P.card≤n := by omega
  let row : X ↪ Fin n := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb (by omega))
  let full (z : Fin n) := if onRow : ∃ x, row x=z then L onRow.choose else univ
  have readRow (x : X) : full (row x)=L x := by
    have yes : ∃ y,row y=row x := ⟨x,rfl⟩
    simp [full,dif_pos yes]
  have outsideSize (z : Fin n) : n-P.card≤(full z \ P).card := by
    have split := card_sdiff_add_card_inter (full z) P
    have atMost : ((full z)∩P).card ≤ P.card := card_le_card inter_subset_right
    suffices Fintype.card X≤(full z).card by omega
    by_cases active : ∃x,row x=z
    · obtain ⟨x,rfl⟩ := active
      simpa only [readRow] using large x
    · have eq : full z=univ := dif_neg active
      rw [eq,card_univ]
      omega
  have rowBound (z : Fin n) : (P \ full z).card≤h := by
    by_cases active : ∃ x,row x=z
    · obtain ⟨x,rfl⟩ := active
      simpa only [readRow] using holes x
    · have eq : full z=univ := dif_neg active
      rw [eq,sdiff_eq_empty_iff_subset.mpr (subset_univ P)]
      simp
  have colBound (a : C) (ha : a∈P) : (univ.filter (fun z => a∉full z)).card≤n-n/16 := by
    have sub : univ.filter (fun z => a∉full z) ⊆ (univ.filter (fun x => a∉L x)).image row := by
      intro z hz
      have no := (mem_filter.mp hz).2
      by_cases active : ∃ x,row x=z
      · obtain ⟨x,rfl⟩ := active
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,readRow x ▸ no⟩,rfl⟩
      · simp [full,active] at no
    exact (card_le_card sub).trans (card_image_le.trans (cols a ha))
  obtain ⟨label,disjoint,rowMiss,support⟩ := prepare P full h n (by simp) wide fit outsideSize rowBound colBound
  let allow (j : Fin n) := univ.filter (fun z => label z j∈full z)
  refine ⟨row,label,allow,?_,disjoint,?_,support⟩
  · intro x j
    simp [allow,readRow]
  · intro z
    have e : n-P.card=Fintype.card X-P.card := by omega
    simpa [allow,e] using rowMiss z
omit [DecidableEq X] in
theorem trimmed (J : Finset C) (L : X → Finset C) (h w : ℕ)
    (master : Fintype.card X≤J.card) (large : ∀ x,Fintype.card X≤(L x).card)
    (wide : 16*(w+3*h+1)+2*h≤J.card) (holes : ∀ x,(J \ L x).card≤h) :
    ∃ (n : ℕ) (row : X ↪ Fin n) (label : Fin n → Fin n → C) (allow : Fin n → Finset (Fin n)),
      n≤Fintype.card C ∧ (∀ x j,row x∈allow j ↔ label (row x) j∈L x) ∧
      (∀ x y i j,label x i=label y j → i=j) ∧
      (∀ x j,w+(univ.filter (fun b => x∉allow b)).card ≤ (allow j).card) := by
  classical
  let m := Fintype.card X
  let col (a : C) := (univ.filter (fun x => a∉L x)).card
  let P := J.filter (fun a => 2*col a≤ m)
  let D := J.filter (fun a => m<2*col a)
  have split : P.card+D.card=J.card := by
    simpa [P,D,not_le] using (card_filter_add_card_filter_not (s:=J) (p:=fun a => 2*col a≤ m))
  have transpose : (∑ a∈J,col a)=∑ x : X,(J.filter (fun a => a∉L x)).card := by
    dsimp [col]
    simp_rw [card_filter]
    rw [sum_comm]
  have low : D.card*m ≤ 2*(∑ x : X,(J.filter (fun a => a∉L x)).card) := calc
    _ = ∑ _a∈D,m := by simp
    _ ≤ ∑ a∈D,2*col a := sum_le_sum (fun a ha => (mem_filter.mp ha).2.le)
    _ ≤ ∑ a∈J,2*col a := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by rw [←mul_sum,transpose]
  have high : (∑ x : X,(J.filter (fun a => a∉L x)).card) ≤ m*h := calc
    _ ≤ ∑ _x : X,h := sum_le_sum (fun x _ => by simpa [sdiff_eq_filter] using holes x)
    _ = _ := by simp [m]
  have trim : D.card≤2*h := by
    by_cases zero : m=0
    · have empty : D=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have lc : col a≤ m := (card_le_univ _)
        have g := (mem_filter.mp ha).2
        omega
      simp [empty]
    · apply Nat.le_of_mul_le_mul_right (c:=m) _ (by omega)
      nlinarith only [low,high]
  let n := max m P.card
  have Psub : P⊆J := filter_subset ..
  have rcap : ∀x,(P \ L x).card≤h := fun x => (card_le_card (by intro a ha; exact mem_sdiff.mpr ⟨Psub (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩ : P \ L x ⊆ J \ L x)).trans (holes x)
  have ccap (a : C) (ha : a∈P) : (univ.filter (fun x => a∉L x)).card≤n-n/16 := by
    have hc := (mem_filter.mp ha).2
    change 2*col a≤ m at hc
    change col a≤n-n/16
    dsimp [n]
    omega
  have ps := card_le_card Psub
  have jcap := card_le_univ J
  have ord : n=max (Fintype.card X) P.card := rfl
  change m≤J.card at master
  have ncap : n≤Fintype.card C := by dsimp [n]; omega
  obtain ⟨row,label,allow,legal,dis,rowCap,sup⟩ := pad P L h n ord (by dsimp [n];omega) ncap large rcap ccap
  refine ⟨n,row,label,allow,ncap,legal,dis,?_⟩
  intro x j
  have a := rowCap x
  have b := sup j
  change _ ≤ h+(m-P.card) at a
  dsimp [n] at b
  omega
end MolloyReed.PrivateLabelTable
end
section
namespace MolloyReed.DecodedFamily
open Finset
open scoped Classical
variable {I C : Type*} [Fintype I] [DecidableEq I] [Inhabited C]
variable (n : I → ℕ)
abbrev State := (i : I) × Fin (n i)
def eligibleRows (allow : (i : I) → Fin (n i) → Finset (Fin (n i))) (a : State n) : Finset (State n) :=
  (allow a.1 a.2).image (Sigma.mk a.1)
def decode (label : (i : I) → Fin (n i) → Fin (n i) → C) (x a : State n) : C :=
  if eq : a.1=x.1 then label x.1 x.2 (Fin.cast (congrArg n eq) a.2) else default
variable (allow : (i : I) → Fin (n i) → Finset (Fin (n i)))
variable (label : (i : I) → Fin (n i) → Fin (n i) → C)
omit [Fintype I] in
theorem admit_same (a x : State n) (ha : x∈eligibleRows n allow a) : x.1=a.1 := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  rfl
omit [Fintype I] in
theorem mem_admit (i : I) (x a : Fin (n i)) :
    Sigma.mk i x∈eligibleRows n allow ⟨i,a⟩ ↔ x∈allow i a := by
  simp [eligibleRows]
omit [Fintype I] in
theorem decode_at (i : I) (x a : Fin (n i)) :
    decode n label ⟨i,x⟩ ⟨i,a⟩=label i x a := by simp [decode]
theorem group_size (i : I) : (univ.filter (fun x : State n => x.1=i)).card≤n i := by
  have sub : univ.filter (fun x : State n => x.1=i) ⊆ (univ : Finset (Fin (n i))).image (Sigma.mk i) := by
    rintro ⟨j,x⟩ hx
    obtain rfl : j=i := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))
theorem room (w : ℕ) (budget : ∀ i x j,w+(univ.filter (fun b => x∉allow i b)).card ≤ (allow i j).card)
    (x a : State n) (eq : x.1=a.1) :
    w+(univ.filter (fun b : State n => b.1=x.1 ∧ x∉eligibleRows n allow b)).card≤(eligibleRows n allow a).card := by
  rcases x with ⟨i,x⟩
  rcases a with ⟨j,a⟩
  obtain rfl : i=j := eq
  have sub : univ.filter (fun b : State n => b.1=i ∧ Sigma.mk i x∉eligibleRows n allow b) ⊆
      (univ.filter (fun b => x∉allow i b)).image (Sigma.mk i) := by
    rintro ⟨j,b⟩ hb
    obtain ⟨same,no⟩ := (mem_filter.mp hb).2
    obtain rfl : j=i := same
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,fun h => no ((mem_admit ..).mpr h)⟩,rfl⟩
  have inject : Function.Injective (@Sigma.mk I (fun j => Fin (n j)) i) := by
    intro x y eq
    simpa using eq
  exact ((Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _).trans (budget i x a)).trans
    (by change _≤((allow i a).image (@Sigma.mk I (fun j => Fin (n j)) i)).card; rw [card_image_of_injective _ inject])
omit [Fintype I] in
theorem separate (dis : ∀ i x y a b,label i x a=label i y b → a=b)
    (x y a b : State n) (xy : x.1=y.1) (xa : x.1=a.1) (yb : y.1=b.1)
    (same : decode n label x a=decode n label y b) : a=b := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases a with ⟨k,a⟩
  rcases b with ⟨l,b⟩
  obtain rfl : i=j := xy
  obtain rfl : i=k := xa
  obtain rfl : i=l := yb
  exact congrArg (Sigma.mk i) (dis i x y a b (by simpa only [decode_at] using same))
end MolloyReed.DecodedFamily
end
section
namespace MolloyReed.DecodedGraph
open Finset IndependentExtension SparseBatches
open scoped Classical
variable {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [DecidableEq I]
def LayoutAt {k : ℕ} (B A : ℕ) (group : X → I) (allow : X → Finset X) (decode : X → X → Fin k) : Prop :=
  ∀ (E : X → Finset X) (N : V → Finset X) (need : X → V → Fin k),
    (∀ x y,y∈E x → x∈E y) → (∀ x y,y∈E x → group x≠group y) →
    (∀ x,A*(E x).card≤k) → (∀ t,(N t).card≤k) →
    (∀ x t u,x∈N t → x∈N u → need x t=need x u → t=u) →
    ∃ p : Equiv.Perm X, (∀x,x∈allow (p x)) ∧ (∀x y,y∈E x → decode x (p x)≠decode y (p y)) ∧
      ∀t,((N t).filter (fun x => decode x (p x)=need x t)).card≤B
omit [Fintype X] in
theorem color {V : Type} [Fintype V] [DecidableEq V] {B A : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (e : G.edgeSet → Fin (d+1)) (deg : ∀ t, G.degree t≤d)
    (he : ∀ a b : G.edgeSet, a≠b → (∃ t, t∈(a:Sym2 V) ∧ t∈(b:Sym2 V)) → e a≠e b)
    (old : V → Option (Fin (d+1))) (T : Finset V) (slot : T ↪ X) (group : X → I)
    (allow : X → Finset X) (decode : X → X → Fin (d+1))
    (table : LayoutAt (V:=V) B A group allow decode)
    (proper : ProperPartial G old) (uncolored : ∀ x∈T, old x=none)
    (groups : ∀ a x,x∈allow a → group x=group a)
    (legal : ∀ (x : T) a,slot x∈allow a → decode (slot x) a∈available G old x.val)
    (separate : ∀ x y a b,group x=group y → group x=group a → group y=group b →
      decode x a=decode y b → a=b)
    (cross : ∀ x : T,A*(univ.filter (fun y : T => G.Adj x.val y.val ∧ group (slot x)≠group (slot y))).card≤d+1) :
    ∃ c : V → Option (Fin (d+1)), Extends c old ∧ ProperPartial G c ∧
      (∀ x∉T,c x=old x) ∧ (∀ x∈T,(c x).isSome=true) ∧
      (∀ x y : T,group (slot x)=group (slot y) → c x.val=c y.val → x=y) ∧
      ∀ t,(incoming G e c t).card≤(incoming G e old t).card+B := by
  classical
  let Z := ↥T
  have inject := slot.injective
  let S (t : V) := univ.filter (fun x : Z => G.Adj t x.val)
  let N (t : V) := (S t).image slot
  have cap (t : V) : (N t).card ≤ d+1 := by
    have le : (S t).card ≤ (G.neighborFinset t).card := card_le_card_of_injOn Subtype.val
      (fun x hx => (G.mem_neighborFinset ..).mpr (mem_filter.mp hx).2) Subtype.val_injective.injOn
    exact card_image_le.trans (le.trans ((G.card_neighborFinset_eq_degree t).trans_le ((deg t).trans (Nat.le_succ _))))
  let lab (z : X) (t : V) := if h : ∃ x : Z, slot x = z then
    (edgeColorAt G e h.choose.val t).getD 0 else 0
  have readSlot (x : Z) (t : V) (ha : G.Adj x.val t) :
      some (lab (slot x) t) = edgeColorAt G e x.val t := by
    have yes : ∃ y : Z, slot y = slot x := ⟨x,rfl⟩
    simp [lab,dif_pos yes,edgeColorAt,ha]
  have readAt (x : Z) (t : V) (ha : G.Adj t x.val) : some (lab (slot x) t) = edgeColorAt G e t x.val := by
    rw [readSlot x t ha.symm]
    simp only [edgeColorAt,dif_pos ha,dif_pos ha.symm]
    exact congrArg some (congrArg e (Subtype.ext Sym2.eq_swap))
  have target (z : X) (t w : V) (ht : z ∈ N t) (hw : z ∈ N w)
      (eq : lab z t = lab z w) : t=w := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,eys⟩ := mem_image.mp hw
    have same := inject eys
    subst y
    have tAdj := ((mem_filter.mp hx).2 : G.Adj t x.val).symm
    have wAdj := ((mem_filter.mp hy).2 : G.Adj w x.val).symm
    exact unique_neighbor_of_edge_color G e he x.val t w _ tAdj wAdj (readSlot x t tAdj).symm
      ((readSlot x w wAdj).symm.trans (congrArg some eq.symm))
  let neighbors (x : Z) := univ.filter (fun y : Z => G.Adj x.val y.val ∧ group (slot x)≠group (slot y))
  let E (r : X) := if h : ∃ x : Z, slot x=r then (neighbors h.choose).image slot else ∅
  have E_of (x : Z) : E (slot x)=(neighbors x).image slot := by
    have yes : ∃ z : Z, slot z=slot x := ⟨x,rfl⟩
    simp [E,dif_pos yes]
  have readE (r l : X) (h : l∈E r) :
      ∃ x y : Z, slot x=r ∧ slot y=l ∧ y∈neighbors x := by
    by_cases active : ∃ x : Z, slot x=r
    · obtain ⟨x,rfl⟩ := active
      rw [E_of] at h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      exact ⟨x,y,rfl,eq,hy⟩
    · simp [E,active] at h
  have sym r l (h : l∈E r) : r∈E l := by
    obtain ⟨x,y,rfl,rfl,near⟩ := readE r l h
    obtain ⟨adj,different⟩ := (mem_filter.mp near).2
    exact (E_of y) ▸ mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,adj.symm,different.symm⟩,rfl⟩
  have validE r l (h : l∈E r) : group r≠group l := by
    obtain ⟨x,y,rfl,rfl,near⟩ := readE r l h
    exact (mem_filter.mp near).2.2
  have feeE r : A*(E r).card≤d+1 := by
    by_cases active : ∃ x : Z, slot x=r
    · obtain ⟨x,rfl⟩ := active
      rw [E_of]
      exact (Nat.mul_le_mul_left A card_image_le).trans (cross x)
    · simp [E,active]
  obtain ⟨p,allowed,noCross,hp⟩ := table E N lab sym validE feeE cap target
  let color (x : Z) := decode (slot x) (p (slot x))
  have distinct (x y : Z) (same : group (slot x)=group (slot y)) (eq : color x=color y) : x=y := by
    exact inject (p.injective (separate _ _ _ _ same (groups _ _ (allowed _)) (groups _ _ (allowed _)) eq))
  have fresh (x : Z) : color x∈available G old x.val := legal _ _ (allowed _)
  let c (x : V) := if h : x ∈ T then some (color ⟨x,h⟩) else old x
  have inside (x : Z) : c x.val = some (color x) := by simp [c,x.property]
  have outside (x : V) (hx : x ∉ T) : c x = old x := by simp [c,hx]
  have keep : Extends c old := by
    intro x a h
    have off : x ∉ T := fun ht => by simp [uncolored x ht] at h
    exact (outside x off).trans h
  have joint : ProperPartial G c := by
    intro x y a adj cx cy
    by_cases tx : x ∈ T <;> by_cases ty : y ∈ T
    · let u : Z := ⟨x,tx⟩
      let v : Z := ⟨y,ty⟩
      have same := Option.some.inj ((inside u).symm.trans (cx.trans (cy.symm.trans (inside v))))
      by_cases own : group (slot u)=group (slot v)
      · exact adj.ne (congrArg Subtype.val (distinct u v own same))
      apply noCross (slot u) (slot v) _ same
      rw [E_of]; exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,adj,own⟩,rfl⟩
    · let u : Z := ⟨x,tx⟩
      have eq := Option.some.inj ((inside u).symm.trans cx)
      have legal : a∈available G old u.val := eq ▸ fresh u
      exact (mem_filter.mp legal).2 y adj ((outside y ty).symm.trans cy)
    · let v : Z := ⟨y,ty⟩
      have eq := Option.some.inj ((inside v).symm.trans cy)
      have legal : a∈available G old v.val := eq ▸ fresh v
      exact (mem_filter.mp legal).2 x adj.symm ((outside x tx).symm.trans cx)
    · exact proper x y a adj ((outside x tx).symm.trans cx) ((outside y ty).symm.trans cy)
  refine ⟨c,keep,joint,outside,(fun x hx => by rw [inside ⟨x,hx⟩]; rfl),?_,?_⟩
  · intro x y same eq
    exact distinct x y same (Option.some.inj ((inside x).symm.trans (eq.trans (inside y))))
  · intro t
    let H := (S t).filter (fun x => color x = lab (slot x) t)
    have size : H.card ≤ B := (card_le_card_of_injOn slot (t := (N t).filter
        (fun z => decode z (p z) = lab z t))
      (fun x h => mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      inject.injOn).trans (hp t)
    have sub : incoming G e c t ⊆ incoming G e old t ∪ H.image Subtype.val := by
      intro x hx
      obtain ⟨near,agree⟩ := mem_filter.mp hx
      by_cases tx : x ∈ T
      · let z : Z := ⟨x,tx⟩
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp near⟩,?_⟩,rfl⟩
        exact Option.some.inj ((inside z).symm.trans (agree.trans (readAt z t ((G.mem_neighborFinset ..).mp near)).symm))
      · exact mem_union_left _ (mem_filter.mpr ⟨near,(outside x tx).symm.trans agree⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans size) _))
end MolloyReed.DecodedGraph
end
section
namespace MolloyReed.DecodedBlocks
open Finset IndependentExtension SparseBatches CoreBoundaryLimits ThinBoundaryFinish
open scoped Classical
def ChooseAt (Q K H A : ℕ) : Prop :=
    ∀ {X : Type} {I : Type} {T : Type} [Fintype X] [DecidableEq X] [DecidableEq I] [Fintype T] [DecidableEq T]
      {k : ℕ} (group : X → I) (allow : X → Finset X) (decode : X → X → Fin k) (E : X → Finset X)
      (N : T → Finset X) (need : X → T → Fin k), K≤k →
      (∀ i,(univ.filter (fun z : X => group z=i)).card≤k) →
      (∀ a x,x∈allow a → group x=group a) →
      (∀ x a,group x=group a → k/Q+(RestrictedSwitching.holes group allow x).card≤(allow a).card) →
      (∀ x a b,group a=group x → group b=group x → decode x a=decode x b → a=b) →
      (∀ x y,y∈E x → x∈E y) → (∀ x y,y∈E x → group x≠group y) →
      (∀ x,A*(E x).card≤k) → (∀ t,(N t).card≤k) →
      (∀ x t u,x∈N t → x∈N u → need x t=need x u → t=u) →
      ∃ p : Equiv.Perm X, (∀ x,x∈allow (p x)) ∧ (∀ x y,y∈E x → decode x (p x)≠decode y (p y)) ∧
        ∀ t,((N t).filter (fun x => decode x (p x)=need x t)).card≤H
theorem choose (Q : ℕ) (Qp : 0<Q) : ∃ K H A,0<A ∧ ChooseAt Q K H A := DecodedLayout.choose Q Qp
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {d : ℕ}
set_option maxHeartbeats 1800000 in
theorem color (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet → Fin (d+1)) (edge : EdgeProper G e) (degree : ∀ t,G.degree t≤d)
    (Q K H A h b : ℕ) (oracle : ChooseAt Q K H A) (large : K≤d+1)
    (old : V→Option (Fin (d+1))) (proper : ProperPartial G old)
    (R : I→Finset V) (J : I→Finset (Fin (d+1)))
    (sep : ∀ i j,i≠j → Disjoint (R i) (R j))
    (unpainted : ∀ i,∀x∈R i,old x=none)
    (size : ∀ i,(R i).card≤(J i).card)
    (lists : ∀ i,∀x∈R i,(R i).card≤(available G old x).card)
    (wide : ∀ i,16*((d+1)/Q+3*h+1)+2*h≤(J i).card)
    (holes : ∀ i,∀x∈R i,(J i\available G old x).card≤h)
    (boundary : ∀ i,∀x∈R i,(blank G old x\R i).card≤b) (scale : A*b≤d+1) :
    ∃ c, Extends c old ∧ ProperPartial G c ∧ (∀x∉univ.biUnion R,c x=old x) ∧
      (∀i,∀x∈R i,(c x).isSome=true) ∧ ∀t,(incoming G e c t).card≤(incoming G e old t).card+H := by
  classical
  choose n row label allow ncap legal dis budget using fun i =>
    PrivateLabelTable.trimmed (X:=↥(R i)) (J i) (fun x => available G old x.val) h ((d+1)/Q)
      (by simpa using size i) (fun x => by simpa using lists i x.val x.property) (wide i)
      (fun x => holes i x.val x.property)
  let Z := DecodedFamily.State n
  let group (z : Z) := z.1
  let eligible := DecodedFamily.eligibleRows n allow
  let decode := DecodedFamily.decode n label
  let T := univ.biUnion R
  let ix (x : T) : I := (mem_biUnion.mp x.property).choose
  have inside (x : T) : x.val∈R (ix x) := (mem_biUnion.mp x.property).choose_spec.2
  let place (x : T) : Z := ⟨ix x,row (ix x) ⟨x.val,inside x⟩⟩
  let get (i : I) (z : Fin (n i)) : Option V :=
    if present : ∃x : R i,row i x=z then some present.choose.val else none
  have read (i : I) (x : R i) : get i (row i x)=some x.val := by
    simp [get]
  let fetch (z : Z) := get z.1 z.2
  have recover (x : T) : fetch (place x)=some x.val := read _ _
  let slot : T ↪ Z := ⟨place,fun x y eq => Subtype.ext (Option.some.inj
    ((recover x).symm.trans ((congrArg fetch eq).trans (recover y))))⟩
  have loc (x : T) : group (slot x)=ix x := rfl
  have sameGroup := DecodedFamily.admit_same n allow
  have distinct := DecodedFamily.separate n label dis
  have availableHere (x : T) (a : Z) (ok : slot x∈eligible a) : decode (slot x) a∈available G old x.val := by
    rcases a with ⟨i,a⟩
    obtain eq : ix x=i := sameGroup _ _ ok
    subst i
    let z : R (ix x) := ⟨x.val,inside x⟩
    change Sigma.mk (ix x) (row (ix x) z)∈DecodedFamily.eligibleRows n allow ⟨ix x,a⟩ at ok
    change DecodedFamily.decode n label ⟨ix x,row (ix x) z⟩ ⟨ix x,a⟩∈available G old x.val
    rw [DecodedFamily.decode_at]
    exact (legal (ix x) z a).mp ((DecodedFamily.mem_admit n allow (ix x) (row (ix x) z) a).mp ok)
  have extBound (x : T) :
      A*(univ.filter (fun y : T => G.Adj x.val y.val ∧ group (slot x)≠group (slot y))).card≤d+1 := by
    have bound := boundary (ix x) x.val (inside x)
    apply le_trans _ scale
    apply Nat.mul_le_mul_left
    apply le_trans _ bound
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro y hy
    obtain ⟨adj,different⟩ := (mem_filter.mp hy).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj,unpainted _ _ (inside y)⟩,
      disjoint_left.mp (sep _ _ (show ix y≠ix x from fun eq => different ((loc x).trans (eq.symm.trans (loc y).symm)))) (inside y)⟩
  have table : DecodedGraph.LayoutAt (V:=V) H A group eligible decode := by
    intro E N need
    apply oracle group eligible decode E N need large _ sameGroup (DecodedFamily.room n allow _ budget)
      (fun x a b ax bx => distinct x x a b rfl ax.symm bx.symm)
    intro i
    exact (DecodedFamily.group_size n i).trans (by simpa using ncap i)
  obtain ⟨c,keep,joint,off,paint,_,load⟩ := DecodedGraph.color G d e degree edge old T slot group eligible decode
    table proper (fun x hx => unpainted _ _ (inside ⟨x,hx⟩)) sameGroup availableHere distinct extBound
  refine ⟨c,keep,joint,off,?_,load⟩
  intro i x hx
  exact paint x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
end MolloyReed.DecodedBlocks
end
section
namespace MolloyReed.UnrestrictedFailureFill
open Finset SparseBatches IndependentExtension ThinBoundaryFinish CoreBoundaryLimits FailurePacking
open scoped Classical
theorem fill (Qbase : ℕ) (Qp : 0<Qbase) :
    ∃ R K B : ℕ, 65536*Qbase≤R ∧ R^3≤K ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      K≤d → ∀ e : G.edgeSet → Fin (d+1), (∀v,G.degree v≤d) → EdgeProper G e →
      ∀ (core : V → Option (Fin (d+1))) (F : Finset V), ProperPartial G core →
      (∀x∈F,core x=none) →
      Partition G core F ((d+1)/Qbase) ((d+1)/R^3) (R^2*((d+1)/R^3)) (R^2*((d+1)/R^3)) →
      ∃ p : V → Option (Fin (d+1)), Extends p core ∧ ProperPartial G p ∧ (∀x∉F,p x=core x) ∧
        (∀x∈F,p x≠none) ∧ ∀t,(incoming G e p t).card≤(incoming G e core t).card+B := by
  classical
  let Q := 512*Qbase
  obtain ⟨K0,H,A,_,oracle⟩ := DecodedBlocks.choose Q (by dsimp [Q]; omega)
  let R := max (65536*Qbase) (6*A)
  let K := max (R^3) K0
  have scale : 65536*Qbase≤R := le_max_left _ _
  have bound : 6*A≤R := le_max_right _ _
  have high : R^3≤K := le_max_left _ _
  refine ⟨R,K,FailurePackingPairs.reductionCost R+H,scale,high,?_⟩
  intro V _ _ G _ d large e deg edge core F proper blank part
  have big : R^3≤d+1 := high.trans (large.trans (Nat.le_succ d))
  let h := R^2*((d+1)/R^3)
  obtain ⟨p,S,J,ret,pc,off,_,pay,remaining,info⟩ := FailurePackingPairs.reduce_all G e edge deg Qbase R
    Qp scale big core proper F blank part
  obtain ⟨budget,width⟩ := table_numbers (d+1) Qbase R A Qp scale bound big
  have row (i : ↥part.blocks) {x : V} (hx : x∈S i) : x∈i.val ∧ p x=none := by
    rw [(info i).1] at hx
    exact mem_filter.mp hx
  have sep (i j : ↥part.blocks) (ne : i≠j) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact disjoint_left.mp (part.separate i.val i.property j.val j.property (fun eq => ne (Subtype.ext eq)))
      (row i hi).1 (row j hj).1
  obtain ⟨w,wp,properW,fixed,painted,charge⟩ := DecodedBlocks.color G e edge deg Q K0 H A (7*h) (6*h)
    oracle ((le_max_right _ _ : K0≤K).trans (large.trans (Nat.le_succ d))) p pc S J sep
    (fun i x hx => (row i hx).2) (fun i => (info i).2.2.2.1) (fun i => (info i).2.2.1)
    (fun i => width _ (info i).2.2.2.2.1) (fun i => (info i).2.2.2.2.2.1)
    (fun i => (info i).2.2.2.2.2.2.1) budget
  refine ⟨w,fun x a val => wp x a (ret x a val),properW,?_,?_,?_⟩
  · intro x outside
    refine (fixed x ?_).trans (off x outside)
    rw [←remaining]
    exact fun hx => outside (mem_filter.mp hx).1
  · intro x inside empty
    have old := PackingSeedTransfer.blank_before wp empty
    have active : x∈univ.biUnion S := by
      rw [←remaining]
      exact mem_filter.mpr ⟨inside,old⟩
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp active
    have yes := painted i x hx
    simp [empty] at yes
  · intro t
    have a := pay t
    have b := charge t
    omega
end MolloyReed.UnrestrictedFailureFill
end
section
namespace MolloyReed.SeededFailurePacking
open Finset SparseBatches SeparatedCliqueExtension ThinBoundaryFinish
open scoped Classical
def thin (R : ℕ) := 2*(2*R^3)^2
noncomputable def tolerance (R : ℕ) : ℝ := 1/(thin R : ℝ)
private theorem fee (R d : ℕ) (Rp : 0<R) :
    tolerance R*((d+1:ℕ):ℝ)^2 + (d:ℝ)*(d/thin R:ℕ) ≤ FailurePacking.density R*((d+1:ℕ):ℝ)^2 := by
  have pos : 0<thin R := by unfold thin; positivity
  have realPos : 0<(thin R:ℝ) := by exact_mod_cast pos
  have cut : ((d/thin R:ℕ):ℝ)*(thin R:ℝ) ≤ d := by exact_mod_cast Nat.div_mul_le_self d (thin R)
  have pay : (d:ℝ)*(d/thin R:ℕ) ≤ tolerance R*((d+1:ℕ):ℝ)^2 := by
    unfold tolerance
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ realPos).mpr
    have mul := mul_le_mul_of_nonneg_left cut (show 0≤(d:ℝ) by positivity)
    push_cast
    nlinarith only [mul, Nat.cast_nonneg d (α:=ℝ)]
  have equality : tolerance R+tolerance R=FailurePacking.density R := by
    unfold tolerance thin FailurePacking.density
    push_cast
    have realR : 0<(R:ℝ) := by exact_mod_cast Rp
    field_simp
    ring
  calc _ ≤ tolerance R*((d+1:ℕ):ℝ)^2+tolerance R*((d+1:ℕ):ℝ)^2 := add_le_add_right pay _
       _ = _ := by rw [←add_mul,equality]
theorem prepare (Q R : ℕ) (Qp : 0<Q) (scale : 65536*(2*Q)≤R) :
    ∃ K P : ℕ, 0<P ∧ 8*P≤K ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), K≤d → (∀ v,G.degree v≤d) → ∀ e : G.edgeSet → Fin (d+1), EdgeProper G e →
      ∀ core : V → Option (Fin (d+1)), ProperPartial G core →
        (∀ x, core x=none → (d+1)/Q≤(available G core x).card) →
      let k := d+1
      let n := k/(2*Q)
      let g := k/R^3
      let h := R^2*g
      ∃ p : V → Option (Fin k), Extends p core ∧ ProperPartial G p ∧
        (∀ t,(incoming G e p t).card≤(incoming G e core t).card+1) ∧
        (∀ w : V → Option (Fin k), Extends w p → ∀ v, Routes G (tolerance R) core v →
          d/P ≤ {a | ∀ x,G.Adj v x → w x≠some a}.ncard) ∧
        (∀ x,p x=none → n≤(available G p x).card) ∧
        Nonempty (FailurePacking.Partition G p ((FailureSetExtension.failures G (tolerance R) core).filter
          (fun x => p x=none)) n g h h) ∧
        0<g ∧ 0<h ∧ 65536*h≤n ∧ k≤2*R*h ∧ h*R≤k ∧ ∀ x,FailurePacking.tag G p g x≤2*R^3 := by
  have Rp : 0<R := by omega
  have tp : 0<thin R := by unfold thin; positivity
  have dp : 0<tolerance R := by unfold tolerance; positivity
  obtain ⟨K,P,Pp,base,seed⟩ := PackingSeedTransfer.prepare dp (thin R) tp
  refine ⟨max K (R^3),P,Pp,base.trans (le_max_left ..),?_⟩
  intro V _ _ G _ d lg deg e edge core proper floorSize k n g h
  have big : R^3≤d+1 := ((le_max_right ..).trans lg).trans (Nat.le_succ d)
  obtain ⟨p,ext,pp,inc,loss,stats,reserve⟩ := seed G d ((le_max_left ..).trans lg) deg e edge core proper
  obtain ⟨gp,gs,floor,upper,budget₁,budget₂,scores⟩ := FailurePacking.scale_numbers k (2*Q) R (by omega) scale big
  change 0<g at gp
  change g≤h at gs
  change 65536*h≤n at floor
  change k≤2*R^3*g at upper
  change g*g+k*g≤h*h at budget₁
  change k*(n-4*h)+2*k*(g*g)≤h*h*(n-4*h) at budget₂
  have small : 2*Q≤thin R := by
    have r3 : R≤R^3 := Nat.le_self_pow (by decide : 3 ≠ 0) R
    have one : 1≤2*R^3 := by omega
    have grow := Nat.mul_le_mul_left (2*R^3) one
    unfold thin
    nlinarith only [scale,r3,grow]
  have keep (x : V) (blank : p x=none) : n≤(available G p x).card := by
    have was := floorSize x (PackingSeedTransfer.blank_before ext blank)
    have half : 2*n≤k/Q := (Nat.le_div_iff_mul_le Qp).mpr (by
      have cut := Nat.div_mul_le_self k (2*Q)
      change 2*(k/(2*Q))*Q≤k
      nlinarith only [cut])
    have cut : d/thin R≤n := (Nat.div_le_div_right (Nat.le_succ d)).trans (Nat.div_le_div_left small (by omega))
    have fee' := loss x
    change k/Q≤_ at was
    omega
  let F := (FailureSetExtension.failures G (tolerance R) core).filter (fun x => p x=none)
  have mixCap := (fee R d Rp).trans scores
  have baseCap : tolerance R*(k:ℝ)^2 ≤ ((g*g:ℕ):ℝ) := by
    change tolerance R*(k:ℝ)^2 + (d:ℝ)*(d/thin R:ℕ) ≤ ((g*g:ℕ):ℝ) at mixCap
    have nonneg : 0≤(d:ℝ)*(d/thin R:ℕ) := by positivity
    linarith
  have mixed (x : V) (hx : x∈F) : MixedExtensionWitness.mass (MixedExtensionFinish.opportunity G p x)≤g*g := by
    exact_mod_cast ((stats x (mem_filter.mp hx).1).1.le.trans mixCap)
  have paired (x : V) (hx : x∈F) : BlankPairWitness.mass G (BlankPairFinish.legal G p) x≤k*(g*g) := by
    have less := (stats x (mem_filter.mp hx).1).2
    have mul := mul_le_mul_of_nonneg_left baseCap (show 0≤(k:ℝ) by positivity)
    change (BlankPairWitness.mass G (BlankPairFinish.legal G p) x:ℝ)<tolerance R*(k:ℝ)^3 at less
    have realBound : (BlankPairWitness.mass G (BlankPairFinish.legal G p) x:ℝ) ≤ (k:ℝ)*((g*g:ℕ):ℝ) := by
      nlinarith only [less,mul]
    exact_mod_cast realBound
  have pack := FailurePacking.pack G p F deg (fun _ hx => (mem_filter.mp hx).2) n g h h gp gs (by omega)
    (fun x hx => keep x (mem_filter.mp hx).2)
    (fun x hx => (Nat.add_le_add_right (mixed x hx) _).trans budget₁)
    (fun x hx => (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (paired x hx)) _).trans (by
      simpa only [Nat.mul_assoc] using budget₂))
  refine ⟨p,ext,pp,inc,reserve,keep,pack,gp,by omega,floor,FailurePacking.palette_le_mul_width k (2*Q) R
    (by omega) scale big,?_,?_⟩
  · have cut := Nat.div_mul_le_self k (R^3)
    change k/R^3*R^3≤k at cut
    change (R^2*(k/R^3))*R≤k
    nlinarith only [cut]
  · intro x
    have cap : (available G p x).card≤k := by simpa [k] using card_le_card (subset_univ (available G p x))
    exact Nat.div_le_of_le_mul (cap.trans (by simpa only [mul_comm g] using upper))
end MolloyReed.SeededFailurePacking
end
section
namespace MolloyReed.Unrestricted
open Finset SparseBatches SeparatedCliqueExtension ThinBoundaryFinish
open scoped Classical
theorem finish_from_floor (Q : ℕ) (Qp : 0<Q) : ∃ K B : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), K≤d → (∀ v,G.degree v≤d) →
      ∀ e : G.edgeSet → Fin (d+1), EdgeProper G e →
      ∀ core : V → Option (Fin (d+1)), ProperPartial G core →
        (∀ x,core x=none → (d+1)/Q≤(available G core x).card) →
      ∃ f : V → Fin (d+1), Extends (fun x => some (f x)) core ∧
        (∀ x y,G.Adj x y → f x≠f y) ∧
        ∀ t,(incoming G e (fun x => some (f x)) t).card≤(incoming G e core t).card+B := by
  obtain ⟨R,J,W,scale,_,fill⟩ := UnrestrictedFailureFill.fill (2*Q) (by omega)
  obtain ⟨K,P,pos,wide,prepare⟩ := SeededFailurePacking.prepare Q R Qp scale
  let price := 2^(8*(8*P)+8)
  refine ⟨max J K,1+W+price,?_⟩
  intro V _ _ G _ d lg deg e edge core proper size
  have large := (le_max_right ..).trans lg
  obtain ⟨p,old,pp,seed,reserve,_,⟨part⟩,_⟩ := prepare G d large deg e edge core proper size
  let F := (FailureSetExtension.failures G (SeededFailurePacking.tolerance R) core).filter (fun x => p x=none)
  obtain ⟨w,wp,ww,_,written,inc⟩ := fill G d ((le_max_left ..).trans lg) e deg edge p F pp
    (fun _ hx => (mem_filter.mp hx).2) part
  have durable (z : V → Option (Fin (d+1))) (zw : Extends z w) (x : V) (blank : z x=none) :
      d/P≤{a | ∀ y,G.Adj x y → z y≠some a}.ncard := by
    have zp : Extends z p := fun y a ha => zw y a (wp y a ha)
    have vacant := PackingSeedTransfer.blank_before zp blank
    apply reserve z zp x
    by_contra fail
    have member : x∈F := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,PackingSeedTransfer.blank_before old vacant,fail⟩,vacant⟩
    exact written x member (PackingSeedTransfer.blank_before zw blank)
  obtain ⟨f,keep,pc,last,_⟩ := finish_fractional_reserve P pos G e d (wide.trans large) deg edge w ww durable
  refine ⟨f,fun x a ha => keep x a (wp x a (old x a ha)),pc,?_⟩
  intro t
  have first := seed t
  have middle := inc t
  have final := last t
  change _ ≤ (incoming G e w t).card+price at final
  omega
theorem compatible : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  obtain ⟨K,B,complete⟩ := finish_from_floor 1 (by decide)
  refine ⟨K,B+1,?_⟩
  intro V _ _ G _ d lg reg e edge
  let c (_ : V) : Option (Fin (d+1)) := none
  have proper : ProperPartial G c := fun x y a _ hx _ => by simp [c] at hx
  have lists (x : V) (_ : c x=none) : (d+1)/1≤(available G c x).card := by simp [available,c]
  obtain ⟨f,_,pc,inc⟩ := complete G d lg (fun x => (reg x).le) e edge c proper lists
  refine ⟨f,pc,?_⟩
  intro t
  have empty : incoming G e c t=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨near,match'⟩ := mem_filter.mp hx
    have adj := (G.mem_neighborFinset ..).mp near
    simp [c,IndependentExtension.edgeColorAt,adj] at match'
  have bound := inc t
  rw [empty,card_empty,zero_add] at bound
  exact (rejects_le_incoming_succ G e edge f t).trans (Nat.succ_le_succ bound)
theorem total_coloring : type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed :=
  OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.main OMA.vizingBound compatible
end MolloyReed.Unrestricted
end
theorem OMA.solution : type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed :=
  MolloyReed.Unrestricted.total_coloring
