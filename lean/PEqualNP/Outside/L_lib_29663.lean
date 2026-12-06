import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_29663_aux

abbrev Clause := Finset (ℕ × Bool)

def Holds (N : ℕ → Finset ℕ) (U : Finset ℕ) (c : ℕ → Bool) : Prop :=
  ∀ x ∈ U, ∃ y ∈ N x, c y = c x

def Bad (N : ℕ → Finset ℕ) (U : Finset ℕ) (C : Clause) : Prop :=
  ¬ ∃ c : ℕ → Bool, Holds N U c ∧ c 0 = true ∧ c 17 = false ∧ ∀ l ∈ C, c l.1 ≠ l.2

def cols (U : Finset ℕ) := U.image (fun x => x % 34)

def ringN (x : ℕ) : Finset ℕ :=
  insert ((x / 34) * 34 + (x % 34 + 1) % 34)
    ((if (x % 34) % 2 = 0 ∧ x / 34 + 1 < 15 then {x + 34} else ∅) ∪
     (if (x % 34) % 2 = 1 ∧ 1 ≤ x / 34 then {x - 34} else ∅))

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux

open Finset

private lemma private_union (A B : Finset ℕ) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have he : A ∪ B = A ∪ (B \ A) := by ext x; simp
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha

private lemma private_trim (J T : Finset ℕ) (B : ℕ → Finset ℕ) :
    (J.biUnion (fun i => B i \ T)) = J.biUnion B \ T := by
  ext x
  simp only [mem_biUnion, mem_sdiff]
  constructor
  · rintro ⟨i, hi, hx, hn⟩
    exact ⟨⟨i, hi, hx⟩, hn⟩
  · rintro ⟨⟨i, hi, hx⟩, hn⟩
    exact ⟨i, hi, hx, hn⟩

private lemma private_disj (J I : Finset ℕ) {K : Finset ℕ} (h : J ⊆ K \ I) :
    Disjoint I J :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h hj)).2 hi

private lemma private_hall (I : Finset ℕ) (B : ℕ → Finset ℕ)
    (hall : ∀ J ⊆ I, J.card ≤ (J.biUnion B).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑I ∧ ∀ i ∈ I, f i ∈ B i := by
  induction I using Finset.strongInductionOn generalizing B with
  | _ I ih =>
    by_cases h : ∃ D : Finset ℕ, D ⊂ I ∧ D.Nonempty ∧ (D.biUnion B).card = D.card
    · obtain ⟨D, hd, hne, heq⟩ := h
      obtain ⟨f, hf, hfm⟩ := ih D hd B fun J hJ => hall J (hJ.trans hd.1)
      have hgHall : ∀ J ⊆ I \ D, J.card ≤ (J.biUnion fun i => B i \ D.biUnion B).card := by
        intro J hJ
        have hl := hall (D ∪ J) (union_subset hd.1 (hJ.trans sdiff_subset))
        rw [card_union_of_disjoint (private_disj J D hJ), union_biUnion,
          private_union, heq] at hl
        rw [private_trim]
        omega
      obtain ⟨g, hg, hgm⟩ := ih (I \ D) (sdiff_ssubset hd.1 hne) _ hgHall
      refine ⟨fun i => if i ∈ D then f i else g i, ?_, ?_⟩
      · intro x hx y hy e
        change x ∈ I at hx
        change y ∈ I at hy
        by_cases hxd : x ∈ D <;> by_cases hyd : y ∈ D <;>
          simp only [hxd, hyd, ite_true, ite_false] at e
        · exact hf hxd hyd e
        · have hn := (mem_sdiff.mp (hgm y (mem_sdiff.mpr ⟨hy, hyd⟩))).2
          exact (hn (e ▸ mem_biUnion.mpr ⟨x, hxd, hfm x hxd⟩)).elim
        · have hn := (mem_sdiff.mp (hgm x (mem_sdiff.mpr ⟨hx, hxd⟩))).2
          exact (hn (e.symm ▸ mem_biUnion.mpr ⟨y, hyd, hfm y hyd⟩)).elim
        · exact hg (mem_sdiff.mpr ⟨hx, hxd⟩) (mem_sdiff.mpr ⟨hy, hyd⟩) e
      · intro x hx
        dsimp only
        split
        · exact hfm x ‹_›
        · exact (mem_sdiff.mp (hgm x (mem_sdiff.mpr ⟨hx, ‹_›⟩))).1
    · by_cases hne : I.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have hb := hall {a} (singleton_subset_iff.mpr ha)
        simp only [card_singleton, singleton_biUnion] at hb
        obtain ⟨b, hbm⟩ := card_pos.mp hb
        have hsmall : ∀ J ⊆ I.erase a, J.card ≤ (J.biUnion fun i => B i \ {b}).card := by
          intro J hJ
          by_cases hn : J.Nonempty
          · have hs : J ⊂ I := lt_of_le_of_lt hJ (erase_ssubset ha)
            have hlt := hall J hs.1
            have hneq : (J.biUnion B).card ≠ J.card := fun e => h ⟨J, hs, hn, e⟩
            have hsub := card_le_card_sdiff_add_card (s := J.biUnion B) (t := {b})
            rw [card_singleton] at hsub
            rw [private_trim]
            omega
          · simp [not_nonempty_iff_eq_empty.mp hn]
        obtain ⟨f, hf, hfm⟩ := ih (I.erase a) (erase_ssubset ha) _ hsmall
        refine ⟨fun i => if i = a then b else f i, ?_, ?_⟩
        · intro x hx y hy e
          change x ∈ I at hx
          change y ∈ I at hy
          by_cases hxa : x = a <;> by_cases hya : y = a <;>
            simp only [hxa, hya, ite_true, ite_false] at e
          · exact hxa.trans hya.symm
          · have hn := (mem_sdiff.mp (hfm y (mem_erase.mpr ⟨hya, hy⟩))).2
            exact (hn (mem_singleton.mpr e.symm)).elim
          · have hn := (mem_sdiff.mp (hfm x (mem_erase.mpr ⟨hxa, hx⟩))).2
            exact (hn (mem_singleton.mpr e)).elim
          · exact hf (mem_erase.mpr ⟨hxa, hx⟩) (mem_erase.mpr ⟨hya, hy⟩) e
        · intro x hx
          dsimp only
          split
          · subst x; exact hbm
          · exact (mem_sdiff.mp (hfm x (mem_erase.mpr ⟨‹_›, hx⟩))).1
      · refine ⟨id, fun _ _ _ _ e => e, ?_⟩
        intro i hi
        exact (hne ⟨i, hi⟩).elim

lemma privateMatching (N : ℕ → Finset ℕ) (U S : Finset ℕ) (hne : U.Nonempty)
    (h : S.card ≤ ((U.biUnion N) \ U).card) :
    ∃ D : Finset ℕ, D ⊂ U ∧ ∃ f : ℕ → ℕ, Set.InjOn f ↑(U \ D) ∧
      ∀ x ∈ U \ D, f x ∈ insert x (N x) \ (S ∪ (D ∪ D.biUnion N)) := by
  let B : ℕ → Finset ℕ := fun i => insert i (N i) \ S
  have allB (J : Finset ℕ) : J.biUnion B = (J ∪ J.biUnion N) \ S := by
    dsimp only [B]
    rw [private_trim]
    apply congrArg (fun F : Finset ℕ => F \ S)
    ext x
    simp only [mem_biUnion, mem_insert, mem_union]
    constructor
    · rintro ⟨i, hi, rfl | hx⟩
      · exact Or.inl hi
      · exact Or.inr ⟨i, hi, hx⟩
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact ⟨x, hx, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inr hx⟩
  have hcard : U.card ≤ (U.biUnion B).card := by
    rw [allB]
    have hle := card_le_card_sdiff_add_card (s := U ∪ U.biUnion N) (t := S)
    rw [private_union] at hle
    omega
  let score (J : Finset ℕ) := (J.card : ℤ) - (J.biUnion B).card
  have h0 : (∅ : Finset ℕ) ∈ U.powerset.erase U := by
    exact mem_erase.mpr ⟨(nonempty_iff_ne_empty.mp hne).symm, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨D, hd, hmax⟩ := exists_max_image (U.powerset.erase U) score ⟨∅, h0⟩
  obtain ⟨hdne, hdu⟩ := mem_erase.mp hd
  have hds : D ⊆ U := mem_powerset.mp hdu
  have hdlt : D ⊂ U := lt_of_le_of_ne hds hdne
  have hall : ∀ J ⊆ U \ D, J.card ≤ (J.biUnion fun i => B i \ D.biUnion B).card := by
    intro J hJ
    have hl : score (D ∪ J) ≤ score D := by
      by_cases huni : D ∪ J = U
      · rw [huni]
        have ht := hmax ∅ h0
        have hem : (∅ : Finset ℕ).biUnion B = ∅ := by ext x; simp
        simp only [score, hem, card_empty, Int.ofNat_zero] at ht ⊢
        omega
      · exact hmax _ (mem_erase.mpr ⟨huni, mem_powerset.mpr
           (union_subset hds (hJ.trans sdiff_subset))⟩)
    dsimp only [score] at hl
    rw [card_union_of_disjoint (private_disj J D hJ), union_biUnion, private_union] at hl
    rw [private_trim]
    omega
  obtain ⟨f, hf, hfm⟩ := private_hall _ _ hall
  refine ⟨D, hdlt, f, hf, ?_⟩
  intro x hx
  have hfx := hfm x hx
  rw [allB] at hfx
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hfx
  obtain ⟨hy, hs⟩ := mem_sdiff.mp hm
  refine mem_sdiff.mpr ⟨hy, ?_⟩
  intro hu
  rcases mem_union.mp hu with hS | hD
  · exact hs hS
  · exact hn (mem_sdiff.mpr ⟨hD, hs⟩)

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux

private lemma colourCopies (p : ℕ → ℕ) (A : Finset ℕ) (c : ℕ → Bool)
    (hp : ∀ a ∈ A, p a = a) :
    ∃ d : ℕ → Bool, (∀ a ∈ A, d a = c a) ∧ ∀ x, d x = d (p x) := by
  classical
  let red : ℕ → Prop := fun x => ∃ n : ℕ, p^[n] x ∈ A ∧ c (p^[n] x) = true
  have shift (x : ℕ) : red x ↔ red (p x) := by
    constructor
    · rintro ⟨n, h⟩
      cases n with
      | zero =>
        change x ∈ A ∧ c x = true at h
        rw [hp x h.1]
        exact ⟨0, h⟩
      | succ n => exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      exact ⟨n.succ, h⟩
  refine ⟨fun x => decide (red x), ?_, ?_⟩
  · intro x hx
    have eq : red x ↔ c x = true := by
      constructor
      · rintro ⟨n, _, hn⟩
        rwa [Function.iterate_fixed (hp x hx) n] at hn
      · exact fun h => ⟨0, hx, h⟩
    simp [eq]
  · intro x
    simp only [shift x]

lemma copyExtend (N : ℕ → Finset ℕ) (L A : Finset ℕ)
    (hne : ∀ x ∈ L, (N x).Nonempty) (f : ℕ → ℕ) (inj : Set.InjOn f ↑L)
    (targets : ∀ x ∈ L, f x ∈ insert x (N x) \ A) (c : ℕ → Bool) :
    ∃ d : ℕ → Bool, (∀ x ∈ A, d x = c x) ∧ Holds N L d := by
  classical
  let next (x : ℕ) : ℕ := if h : x ∈ L then (hne x h).choose else x
  have next_mem (x : ℕ) (h : x ∈ L) : next x ∈ N x := by
    simpa only [next, dite_eq_left h] using (hne x h).choose_spec
  let source (x : ℕ) : ℕ := if f x = x then next x else x
  have instructions (y : ℕ) :
      ∃ z : ℕ, (y ∈ A → z = y) ∧ ∀ x ∈ L, f x = y → z = source x := by
    by_cases h : ∃ x ∈ L, f x = y
    · obtain ⟨x, hx, rfl⟩ := h
      refine ⟨source x, fun hy => ((Finset.mem_sdiff.mp (targets x hx)).2 hy).elim, ?_⟩
      intro u hu he
      exact congrArg source (inj hx hu he.symm)
    · exact ⟨y, fun _ => rfl, fun x hx he => (h ⟨x, hx, he⟩).elim⟩
  choose p hp hmatch using instructions
  obtain ⟨d, hd, copy⟩ := colourCopies p A c hp
  refine ⟨d, hd, ?_⟩
  intro x hx
  have he : d (f x) = d (source x) := (copy (f x)).trans (congrArg d (hmatch _ x hx rfl))
  by_cases h : f x = x
  · exact ⟨next x, next_mem x hx, by simpa only [source, h, ite_true] using he.symm⟩
  · have hy := Finset.mem_insert.mp (Finset.mem_sdiff.mp (targets x hx)).1
    exact ⟨f x, hy.resolve_left h, by simpa only [source, ite_eq_right h] using he⟩

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux

private lemma clockwiseCover (P : ℕ → Prop) (j : ℕ) (hj : j < 34) (hp : P j)
    (step : ∀ i : ℕ, i < 34 → P i → P ((i + 1) % 34)) (i : ℕ) (hi : i < 34) : P i := by
  have reach (n : ℕ) : P ((j + n) % 34) := by
    induction n with
    | zero => simpa [Nat.mod_eq_of_lt hj] using hp
    | succ n ih =>
      have hh := step ((j + n) % 34) (by omega) ih
      rw [show ((j + n) % 34 + 1) % 34 = (j + n.succ) % 34 by omega] at hh
      exact hh
  have hu := reach (34 + i - j)
  rw [show (j + (34 + i - j)) % 34 = i by omega] at hu
  exact hu

lemma fullBoundary (U : Finset ℕ) (h : (cols U).card ≤ 22) (j : ℕ) (hj : j < 34)
    (hf : ∀ r : ℕ, r < 15 → r * 34 + j ∈ U) :
    15 ≤ ((U.biUnion ringN) \ U).card := by
  have hrows : Finset.range 15 ⊆ ((U.biUnion ringN) \ U).image (fun x => x / 34) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    by_contra hn
    have step (i : ℕ) (hi : i < 34) (hu : r * 34 + i ∈ U) :
        r * 34 + (i + 1) % 34 ∈ U := by
      by_contra hout
      apply hn
      refine Finset.mem_image.mpr ⟨r * 34 + (i + 1) % 34, ?_, by omega⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨r * 34 + i, hu, ?_⟩, hout⟩
      unfold ringN
      rw [show (r * 34 + i) / 34 = r by omega, show (r * 34 + i) % 34 = i by omega]
      exact Finset.mem_insert_self _ _
    have hall : Finset.range 34 ⊆ cols U := by
      intro i hi
      have hu := clockwiseCover (fun k => r * 34 + k ∈ U) j hj (hf r hr') step i
        (Finset.mem_range.mp hi)
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_image.mpr ⟨r * 34 + i, hu, by omega⟩
    have hcard := Finset.card_le_card hall
    rw [Finset.card_range] at hcard
    omega
  have hcard := Finset.card_le_card hrows
  rw [Finset.card_range] at hcard
  exact hcard.trans Finset.card_image_le

lemma boundaryOutside (U : Finset ℕ) (hn : U.Nonempty) (h : (cols U).card ≤ 22) :
    ∃ j ∈ cols ((U.biUnion ringN) \ U), j ∉ cols U := by
  by_contra hnone
  have step (i : ℕ) (_hi : i < 34) (hu : i ∈ cols U) : (i + 1) % 34 ∈ cols U := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    let y := (x / 34) * 34 + (x % 34 + 1) % 34
    have hy : y % 34 = (x % 34 + 1) % 34 := by unfold y; omega
    by_contra hout
    have hyn : y ∉ U := fun hmem => hout (Finset.mem_image.mpr ⟨y, hmem, hy⟩)
    have hb : y ∈ (U.biUnion ringN) \ U := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, hyn⟩
      exact Finset.mem_insert_self _ _
    exact hnone ⟨_, Finset.mem_image.mpr ⟨y, hb, hy⟩, hout⟩
  obtain ⟨x, hx⟩ := hn
  have hstart : x % 34 ∈ cols U := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hall : Finset.range 34 ⊆ cols U := by
    intro i hi
    exact clockwiseCover (fun k => k ∈ cols U) (x % 34) (by omega) hstart step i
      (Finset.mem_range.mp hi)
  have hcard := Finset.card_le_card hall
  rw [Finset.card_range] at hcard
  omega

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux
open Finset

lemma fullNext (U : Finset ℕ) (x : ℕ) (hx : x ∈ U) (hu : x < 510)
    (h0 : x % 34 ∉ cols ((U.biUnion ringN) \ U))
    (h1 : (x % 34 + 1) % 34 ∉ cols ((U.biUnion ringN) \ U)) :
    ∀ r : ℕ, r < 15 → r * 34 + (x % 34 + 1) % 34 ∈ U := by
  have step {u v c : ℕ} (hu' : u ∈ U) (hv : v ∈ ringN u) (hc : v % 34 = c)
      (hn : c ∉ cols ((U.biUnion ringN) \ U)) : v ∈ U := by
    by_contra h
    exact hn (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hu',hv⟩,h⟩,hc⟩)
  have up {c s t : ℕ} (hc : c < 34) (he : c % 2 = 0)
      (hn : c ∉ cols ((U.biUnion ringN) \ U)) (hs : s * 34 + c ∈ U)
      (hst : s ≤ t) (ht : t < 15) : t * 34 + c ∈ U := by
    induction t, hst using Nat.le_induction with
    | base => exact hs
    | succ k _ ih =>
      apply step (ih (by omega)) _ (by omega) hn
      apply mem_insert_of_mem
      apply mem_union_left
      rw [ite_eq_left (show (k * 34 + c) % 34 % 2 = 0 ∧ (k * 34 + c) / 34 + 1 < 15 by omega)]
      exact mem_singleton.mpr (by omega)
  have down {c s t : ℕ} (hc : c < 34) (he : c % 2 = 1)
      (hn : c ∉ cols ((U.biUnion ringN) \ U)) (hs : s * 34 + c ∈ U)
      (hts : t ≤ s) : t * 34 + c ∈ U := by
    induction hts using Nat.decreasingInduction with
    | self => exact hs
    | of_succ k _ ih =>
      apply step ih _ (by omega) hn
      apply mem_insert_of_mem
      apply mem_union_right
      rw [ite_eq_left (show ((k + 1) * 34 + c) % 34 % 2 = 1 ∧
        1 ≤ ((k + 1) * 34 + c) / 34 by omega)]
      exact mem_singleton.mpr (by omega)
  have across {k : ℕ} (hk : k * 34 + x % 34 ∈ U) :
      k * 34 + (x % 34 + 1) % 34 ∈ U := by
    apply step hk _ (by omega) h1
    exact mem_insert.mpr (Or.inl (by omega))
  have start : x / 34 * 34 + x % 34 ∈ U := by
    rwa [show x / 34 * 34 + x % 34 = x by omega]
  intro r hr
  by_cases he : x % 34 % 2 = 0
  · have last := up (by omega) he h0 start (show x / 34 ≤ 14 by omega) (by decide)
    exact down (by omega) (by omega) h1 (across last) (by omega)
  · have first := down (by omega) (by omega) h0 start (Nat.zero_le _)
    exact up (by omega) (by omega) h1 (across first) (Nat.zero_le _) hr

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux

lemma emptyOK (U : Finset ℕ) (hU : U ⊆ Finset.range 510) (h : (cols U).card ≤ 11) :
    ¬ Bad ringN U ∅ := by
  have small : (Finset.range 17 ∪ cols U).card < (Finset.range 34).card := by
    have le := Finset.card_union_le (Finset.range 17) (cols U)
    rw [Finset.card_range] at le ⊢
    omega
  obtain ⟨j,hj,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have lt : j < 34 := Finset.mem_range.mp hj
  have ge : 17 ≤ j := Nat.le_of_not_lt fun e => miss (Finset.mem_union.mpr (.inl (Finset.mem_range.mpr e)))
  let c : ℕ → Bool := fun x => decide (x = 0 ∨ j < x)
  intro bad
  apply bad
  refine ⟨c,?_,by simp [c],by simp [c]; omega,by simp⟩
  intro x hx
  have xmax := Finset.mem_range.mp (hU hx)
  have diff : x % 34 ≠ j := by
    intro e
    exact miss (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x,hx,e⟩)))
  by_cases zero : x = 0
  · subst x
    exact ⟨34,by simp [ringN],by simp [c,lt]⟩
  · refine ⟨(x / 34) * 34 + (x % 34 + 1) % 34,Finset.mem_insert_self _ _,?_⟩
    simp only [c,decide_eq_decide]
    omega

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux
open Finset

lemma fewColumns (U : Finset ℕ) (hU : U ⊆ range 510) (hc : (cols U).card ≤ 22)
    (hb : ((U.biUnion ringN) \ U).card ≤ 6) : (cols U).card ≤ 11 := by
  let B := (U.biUnion ringN) \ U
  let prev := fun a : ℕ => (a+33)%34
  have cover : cols U ⊆ cols B ∪ (cols B).image prev := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    by_cases h : x % 34 ∈ cols B
    · exact mem_union.mpr (.inl h)
    by_cases t : (x%34+1)%34 ∈ cols B
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,t,by unfold prev; omega⟩))
    have hf := fullNext U x hx (mem_range.mp (hU hx)) h t
    have big := fullBoundary U hc ((x%34+1)%34) (by omega) hf
    omega
  have s : (cols B).card ≤ 6 := le_trans card_image_le hb
  have cap : (cols B ∪ (cols B).image prev).card ≤ 12 :=
    le_trans (card_union_le _ _) (le_trans (Nat.add_le_add s (le_trans card_image_le s)) (by decide))
  rcases eq_empty_or_nonempty U with he|hn
  · simp [he,cols]
  obtain ⟨j,hj,miss⟩ := boundaryOutside U hn hc
  have lt : (cols U).card < (cols B ∪ (cols B).image prev).card :=
    card_lt_card ((ssubset_iff_of_subset cover).mpr ⟨j,mem_union.mpr (.inl hj),miss⟩)
  omega

lemma shrinkSupport
    (matching : ∀ (N : ℕ → Finset ℕ) (U S : Finset ℕ), U.Nonempty →
      S.card ≤ ((U.biUnion N) \ U).card →
      ∃ D : Finset ℕ, D ⊂ U ∧ ∃ f : ℕ → ℕ, Set.InjOn f ↑(U \ D) ∧
        ∀ x ∈ U \ D, f x ∈ insert x (N x) \ (S ∪ (D ∪ D.biUnion N)))
    (U : Finset ℕ) (C : Clause) (hU : U ⊆ range 510) (hc : (cols U).card ≤ 22)
    (hw : C.card ≤ 5) (hb : Bad ringN U C) :
    ∃ V ⊆ range 510, (cols V).card ≤ 11 ∧ Bad ringN V C := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : ((U.biUnion ringN) \ U).card ≤ 6
    · exact ⟨U,hU,fewColumns U hU hc small,hb⟩
    have ne : U.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he] at small
      simp at small
    let S : Finset ℕ := insert 0 (insert 17 (C.image Prod.fst))
    have size : S.card ≤ ((U.biUnion ringN) \ U).card := by
      have hi : (C.image Prod.fst).card ≤ 5 := le_trans card_image_le hw
      have h1 := card_insert_le 17 (C.image Prod.fst)
      have h0 := card_insert_le 0 (insert 17 (C.image Prod.fst))
      unfold S
      omega
    obtain ⟨D,hd,f,hin,hout⟩ := matching ringN U S ne size
    have ss : cols D ⊆ cols U := Finset.image_mono _ hd.1
    apply ih D hd (Subset.trans hd.1 hU) (le_trans (card_le_card ss) hc)
    rintro ⟨c,hcD,t0,t1,hl⟩
    have hn : ∀ x ∈ U \ D, (ringN x).Nonempty :=
      fun x _ => ⟨_,mem_insert_self _ _⟩
    obtain ⟨d,fix,good⟩ := copyExtend ringN (U \ D) (S ∪ (D ∪ D.biUnion ringN)) hn f hin hout c
    have pin (x : ℕ) (hs : x ∈ S) := fix x (mem_union.mpr (.inl hs))
    apply hb
    refine ⟨d,?_,(pin 0 (mem_insert_self _ _)).trans t0,
      (pin 17 (mem_insert_of_mem (mem_insert_self _ _))).trans t1,?_⟩
    · intro x hx
      by_cases hd' : x ∈ D
      · obtain ⟨y,hy,eq⟩ := hcD x hd'
        have fx := fix x (mem_union.mpr (.inr (mem_union.mpr (.inl hd'))))
        have fy := fix y (mem_union.mpr (.inr (mem_union.mpr (.inr (mem_biUnion.mpr ⟨x,hd',hy⟩)))))
        exact ⟨y,hy,fy.trans (eq.trans fx.symm)⟩
      · exact good x (mem_sdiff.mpr ⟨hx,hd'⟩)
    · intro l he
      have h : l.1 ∈ S := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Prod.fst he))
      rw [pin l.1 h]
      exact hl l he

end PEqualNP.Outside.L_lib_29663_aux

namespace PEqualNP.Outside.L_lib_29663_aux

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def neighbors (v : ℕ) : List ℕ :=
  ((v / 34) * 34 + (v % 34 + 1) % 34) ::
    ((if (v % 34) % 2 = 0 ∧ v / 34 + 1 < 15 then [v + 34] else ([] : List ℕ)) ++
     (if (v % 34) % 2 = 1 ∧ 1 ≤ v / 34 then [v - 34] else ([] : List ℕ)))

lemma ring_length : (Ring 15 34).length = 510 := by
  simp [Ring]

lemma ring_lookup (v : ℕ) (hv : v < 510) : (Ring 15 34).getD v [] = neighbors v := by
  change ((List.range 510).map neighbors).getD v [] = neighbors v
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

lemma inputs_of_vertices (G : Clause → Prop)
    (start : G {(0, true)}) (stop : G {(17, false)})
    (adj : ∀ v : ℕ, v < 510 → ∀ b : Bool,
      G (insert (v,b) ((neighbors v).toFinset.image fun y => (y,!b)))) :
    ∀ D ∈ Cls (Ring 15 34) 0 17, G D := by
  intro D hd
  simp only [Cls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, ring_length] at hd
  rcases hd with ((rfl | rfl) | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
  · exact start
  · exact stop
  · rw [ring_lookup v hv]
    exact adj v hv false
  · rw [ring_lookup v hv]
    exact adj v hv true

lemma neighbors_finset (v : ℕ) : (neighbors v).toFinset = ringN v := by
  unfold neighbors ringN
  split <;> split <;> simp

def SmallBad (C : Clause) : Prop :=
  ∃ U ⊆ Finset.range 510, (cols U).card ≤ 11 ∧ Bad ringN U C

lemma graph_bad (v : ℕ) (b : Bool) :
    Bad ringN {v} (insert (v,b) ((ringN v).image fun y => (y,!b))) := by
  rintro ⟨c, hc, _, _, hl⟩
  obtain ⟨y, hy, he⟩ := hc v (Finset.mem_singleton_self v)
  have hv : c v ≠ b := hl (v,b) (Finset.mem_insert_self _ _)
  have hn : c y ≠ !b :=
    hl (y,!b) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,hy,rfl⟩))
  rw [he] at hn
  cases b <;> cases h : c v <;> simp [h] at hv hn

lemma small_inputs : ∀ D ∈ Cls (Ring 15 34) 0 17, SmallBad D := by
  apply inputs_of_vertices SmallBad
  · refine ⟨∅, Finset.empty_subset _, by simp [cols], ?_⟩
    rintro ⟨c, _, h0, _, hl⟩
    exact hl (0,true) (Finset.mem_singleton_self _) h0
  · refine ⟨∅, Finset.empty_subset _, by simp [cols], ?_⟩
    rintro ⟨c, _, _, h1, hl⟩
    exact hl (17,false) (Finset.mem_singleton_self _) h1
  · intro v hv b
    rw [neighbors_finset]
    exact ⟨{v}, Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hv),
      by simp [cols], graph_bad v b⟩

lemma bad_resolve {U V : Finset ℕ} {A B : Clause} (x : ℕ)
    (ha : Bad ringN U A) (hb : Bad ringN V B) :
    Bad ringN (U ∪ V) (A.erase (x,true) ∪ B.erase (x,false)) := by
  rintro ⟨c,hc,h0,h1,hl⟩
  cases hx : c x with
  | false =>
    apply ha
    refine ⟨c, fun z hz => hc z (Finset.mem_union.mpr (Or.inl hz)), h0, h1, ?_⟩
    intro p hp
    by_cases e : p = (x,true)
    · subst p
      simp [hx]
    · exact hl p (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨e,hp⟩)))
  | true =>
    apply hb
    refine ⟨c, fun z hz => hc z (Finset.mem_union.mpr (Or.inr hz)), h0, h1, ?_⟩
    intro p hp
    by_cases e : p = (x,false)
    · subst p
      simp [hx]
    · exact hl p (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨e,hp⟩)))

lemma from_semantic
    (shrink : ∀ (U : Finset ℕ) (C : Clause), U ⊆ Finset.range 510 →
      (cols U).card ≤ 22 → C.card ≤ 5 → Bad ringN U C →
      ∃ V ⊆ Finset.range 510, (cols V).card ≤ 11 ∧ Bad ringN V C)
    (empty : ∀ U : Finset ℕ, U ⊆ Finset.range 510 → (cols U).card ≤ 11 → ¬ Bad ringN U ∅) :
let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 15 34) 0 17) 5 ∅ := by
  change ¬ Der (Cls (Ring 15 34) 0 17) 5 ∅
  intro h
  have hend : SmallBad ∅ := by
    refine h SmallBad small_inputs ?_
    intro A B x ha hb _ _ _ hw
    obtain ⟨U,hu,hnu,huA⟩ := ha
    obtain ⟨V,hv,hnv,hvB⟩ := hb
    apply shrink (U ∪ V) _ (Finset.union_subset hu hv) _ hw (bad_resolve x huA hvB)
    rw [show cols (U ∪ V) = cols U ∪ cols V by simp [cols, Finset.image_union]]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hnu hnv)
  obtain ⟨U,hu,hnu,hu0⟩ := hend
  exact empty U hu hnu hu0

end PEqualNP.Outside.L_lib_29663_aux

open PEqualNP.Outside.L_lib_29663_aux

theorem PEqualNP.Outside.L_lib_29663 :
    let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 15 34) 0 17) 5 ∅ := by
  exact from_semantic (shrinkSupport privateMatching) emptyOK
