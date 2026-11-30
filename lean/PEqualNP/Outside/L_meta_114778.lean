import PEqualNP.Defs
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_meta_114778
namespace Signed

abbrev BF (α : Type) := α → Bool
abbrev Pool (α : Type) := BF α → Prop
def neg {α : Type} (f : BF α) : BF α := fun x => !f x
def both {α : Type} (f g : BF α) : BF α := fun x => f x && g x
def add {α : Type} (P : Pool α) (g : BF α) : Pool α := fun f => P f ∨ f = g
inductive Av {α : Type} (P : Pool α) : BF α → Prop where
  | const (b : Bool) : Av P (fun _ => b)
  | pos {f} : P f → Av P f
  | minus {f} : P f → Av P (neg f)
inductive Reach {α : Type} : Pool α → Nat → BF α → Prop where
  | done {P k f} : Av P f → Reach P k f
  | gate {P k a b f} : Av P a → Av P b → Reach (add P (both a b)) k f → Reach P (k+1) f
abbrev rows (n : Nat) := Fin n → Bool
def inputs (n : Nat) : Pool (rows n) := fun f => ∃ i : Fin n, f = fun x => x i

def Stable {α β : Type} (t : Bool → β → α) (f : BF α) := f ∘ t false = f ∘ t true
def Const {α : Type} (f : BF α) := ∃ z : Bool, f = fun _ => z

private theorem invneg {α} (f : BF α) : neg (neg f) = f := by
  funext x
  simp [neg]
theorem av_neg {α} {P : Pool α} {f} (h : Av P f) : Av P (neg f) := by
  cases h with
  | const b => exact Av.const (!b)
  | pos hp => exact Av.minus hp
  | minus hp => rw [invneg]; exact Av.pos hp
private theorem av_const {α} {P : Pool α} {f} (h : Const f) : Av P f := by
  obtain ⟨z,rfl⟩ := h
  exact Av.const z
private theorem neg_const {α} {f : BF α} (h : Const f) : Const (neg f) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨!z,rfl⟩
private theorem neg_stable {α β} {t : Bool → β → α} {f} (h : Stable t f) : Stable t (neg f) :=
  congrArg neg h
private theorem and_stable {α β} {t : Bool → β → α} {a b}
    (h : Stable t a) (j : Stable t b) : Stable t (both a b) :=
  by
    change both (a ∘ t false) (b ∘ t false) = both (a ∘ t true) (b ∘ t true)
    rw [show a ∘ t false = a ∘ t true from h, show b ∘ t false = b ∘ t true from j]
private theorem and_comm {α} (a b : BF α) : both a b = both b a := by
  funext x
  exact Bool.and_comm _ _
private theorem left_const {α} {P : Pool α} {a b : BF α}
    (h : Const a) (hb : Av P b) : Av P (both a b) := by
  obtain ⟨z,rfl⟩ := h
  cases z
  · exact Av.const false
  · have eq : both (fun _ => true) b = b := by funext x; simp [both]
    rw [eq]
    exact hb
private theorem right_const {α} {P : Pool α} {a b : BF α}
    (h : Const b) (ha : Av P a) : Av P (both a b) := by
  rw [and_comm]
  exact left_const h ha
private theorem av_map {α β} {P : Pool α} {Q : Pool β} {t : β → α}
    (hm : ∀ g, P g → Av Q (g ∘ t)) {a} (h : Av P a) : Av Q (a ∘ t) := by
  cases h with
  | const z => exact Av.const z
  | pos hp => exact hm _ hp
  | minus hp => exact av_neg (hm _ hp)
private theorem av_lift {α} {P : Pool α} {a} (h : Av P a) (b : BF α) : Av (add P b) a := by
  cases h with
  | const z => exact Av.const z
  | pos hp => exact Av.pos (.inl hp)
  | minus hp => exact Av.minus (.inl hp)
private theorem lifted {α β} {P : Pool α} {Q : Pool β} {t : β → α}
    (hm : ∀ g, P g → Av Q (g ∘ t)) (a : BF α) :
    ∀ g, add P a g → Av (add Q (a ∘ t)) (g ∘ t) := by
  intro g hg
  rcases hg with h|rfl
  · exact av_lift (hm _ h) _
  · exact Av.pos (.inr rfl)
private theorem kept {α β} {P : Pool α} {Q : Pool β} {t : β → α}
    (hm : ∀ g, P g → Av Q (g ∘ t)) {a : BF α} (ha : Av Q (a ∘ t)) :
    ∀ g, add P a g → Av Q (g ∘ t) := by
  intro g hg
  rcases hg with h|rfl
  · exact hm _ h
  · exact ha
theorem transfer {α β} (t : β → α) {P : Pool α} {Q : Pool β} {s f}
    (hr : Reach P s f) (hm : ∀ g, P g → Av Q (g ∘ t)) : Reach Q s (f ∘ t) := by
  induction hr generalizing Q with
  | done h => exact Reach.done (av_map hm h)
  | gate ha hb hr ih =>
    exact Reach.gate (av_map hm ha) (av_map hm hb) (ih (lifted hm _))
private theorem av_prop {α β} {t : Bool → β → α} {P : Pool α} {b : Bool}
    (hp : ∀ g, P g → Stable t g ∨ Const (g ∘ t b)) {a} (ha : Av P a) :
    Stable t a ∨ Const (a ∘ t b) := by
  cases ha with
  | const z => exact .inl rfl
  | pos h => exact hp _ h
  | minus h =>
    rcases hp _ h with hs|hc
    · exact .inl (neg_stable hs)
    · exact .inr (neg_const hc)
private theorem av_all {α β} {t : Bool → β → α} {P : Pool α}
    (hp : ∀ g, P g → Stable t g ∨ ∀ b, Const (g ∘ t b)) {a} (ha : Av P a) :
    Stable t a ∨ ∀ b, Const (a ∘ t b) := by
  cases ha with
  | const z => exact .inl rfl
  | pos h => exact hp _ h
  | minus h =>
    rcases hp _ h with hs|hc
    · exact .inl (neg_stable hs)
    · exact .inr (fun b => neg_const (hc b))

theorem single_save {α β : Type} (t : Bool → β → α) (b : Bool)
    (P : Pool α) (Q : Pool β) (f : BF α) (s : Nat)
    (hr : Reach P s f) (hm : ∀ g, P g → Av Q (g ∘ t b))
    (hp : ∀ g, P g → Stable t g ∨ Const (g ∘ t b))
    (hd : ¬ Stable t f) (hn : ¬ Const (f ∘ t b)) :
    ∃ k, k+1 ≤ s ∧ Reach Q k (f ∘ t b) := by
  induction hr generalizing Q with
  | done h => exact ((av_prop hp h).elim hd hn).elim
  | @gate P k a c f ha hc hr ih =>
    rcases av_prop hp ha with hsa|hca
    · rcases av_prop hp hc with hsc|hcc
      · have hs := and_stable hsa hsc
        obtain ⟨v,hv,hout⟩ := ih (add Q (both a c ∘ t b)) (lifted hm _) (by
          intro g hg
          rcases hg with h|rfl
          · exact hp _ h
          · exact .inl hs) hd hn
        exact ⟨v+1, by omega, Reach.gate (av_map hm ha) (av_map hm hc) hout⟩
      · have hnew := right_const hcc (av_map hm ha)
        exact ⟨k,by omega,transfer _ hr (kept hm hnew)⟩
    · have hnew := left_const hca (av_map hm hc)
      exact ⟨k,by omega,transfer _ hr (kept hm hnew)⟩

private theorem absorbing {α β} {t : Bool → β → α} {a : BF α} (hs : ¬ Stable t a)
    (hc : ∀ b, Const (a ∘ t b)) : ∃ b, a ∘ t b = fun _ => false := by
  obtain ⟨u,hu⟩ := hc false
  obtain ⟨v,hv⟩ := hc true
  cases u <;> cases v
  · exact ⟨false,hu⟩
  · exact ⟨false,hu⟩
  · exact ⟨true,hv⟩
  · exact (hs (hu.trans hv.symm)).elim

theorem double_save {α β : Type} (t : Bool → β → α)
    (P : Pool α) (Q : Bool → Pool β) (f : BF α) (s : Nat) (hr : Reach P s f)
    (hm : ∀ b g, P g → Av (Q b) (g ∘ t b))
    (hp : ∀ g, P g → Stable t g ∨ ∀ b, Const (g ∘ t b))
    (hd : ¬ Stable t f) (hn : ∀ b, ¬ Const (f ∘ t b)) :
    ∃ (b : Bool) (k : Nat), k+2 ≤ s ∧ Reach (Q b) k (f ∘ t b) := by
  classical
  induction hr generalizing Q with
  | done h =>
    exact ((av_all hp h).elim hd (fun j => hn false (j false))).elim
  | @gate P k a c f ha hc hr ih =>
    by_cases hsa : Stable t a
    · by_cases hsc : Stable t c
      · have hs := and_stable hsa hsc
        obtain ⟨j,v,hv,hout⟩ := ih (fun b => add (Q b) (both a c ∘ t b))
          (fun b => lifted (hm b) _) (by
            intro g hg
            rcases hg with h|rfl
            · exact hp _ h
            · exact .inl hs) hd hn
        exact ⟨j,v+1,by omega,Reach.gate (av_map (hm j) ha) (av_map (hm j) hc) hout⟩
      · obtain ⟨j,hfalse⟩ := absorbing hsc ((av_all hp hc).resolve_left hsc)
        have hcst : Const (both a c ∘ t j) := by
          refine ⟨false,?_⟩
          change both (a ∘ t j) (c ∘ t j) = _
          rw [hfalse]
          funext x
          simp [both]
        obtain ⟨v,hv,hout⟩ := single_save t j _ (Q j) f k hr (kept (hm j) (av_const hcst)) (by
          intro g hg
          rcases hg with h|rfl
          · exact (hp _ h).imp_right (fun hh => hh j)
          · exact .inr hcst) hd (hn j)
        exact ⟨j,v,by omega,hout⟩
    · obtain ⟨j,hfalse⟩ := absorbing hsa ((av_all hp ha).resolve_left hsa)
      have hcst : Const (both a c ∘ t j) := by
        refine ⟨false,?_⟩
        change both (a ∘ t j) (c ∘ t j) = _
        rw [hfalse]
        rfl
      obtain ⟨v,hv,hout⟩ := single_save t j _ (Q j) f k hr (kept (hm j) (av_const hcst)) (by
        intro g hg
        rcases hg with h|rfl
        · exact (hp _ h).imp_right (fun hh => hh j)
        · exact .inr hcst) hd (hn j)
      exact ⟨j,v,by omega,hout⟩

def negMask (x : Nat) : Nat := 255 ^^^ x

/-- In the final step, only operands whose set bits cover the target can work. -/
def andHit (t : Nat) (xs : List Nat) := xs.any fun a =>
  (a &&& t == t) && xs.any fun b => a &&& b == t

def search (t : Nat) : Nat → List Nat → Bool
  | 0, xs => xs.contains t
  | 1, xs => xs.contains t || andHit t xs || andHit (negMask t) xs
  | d+2, xs => xs.contains t || xs.any fun a => xs.any fun b =>
      a ≤ b && search t (d+1) ((a &&& b) :: negMask (a &&& b) :: xs)

theorem search_mem {t d : Nat} {xs : List Nat} (h : t ∈ xs) :
    search t d xs = true := by
  cases d with
  | zero => exact List.contains_iff_mem.mpr h
  | succ d => cases d <;> simp [search,h]

private theorem make_hit {xs : List Nat} {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) :
    andHit (a &&& b) xs = true := by
  apply List.any_eq_true.mpr
  refine ⟨a,ha,Bool.and_eq_true_iff.mpr ⟨?_,List.any_eq_true.mpr ⟨b,hb,by simp⟩⟩⟩
  simp [← Nat.and_assoc]

theorem search_gate {t d : Nat} {xs : List Nat} {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs)
    (h : search t d ((a &&& b) :: negMask (a &&& b) :: xs) = true) :
    search t (d+1) xs = true := by
  cases d with
  | zero =>
    have hm := List.contains_iff_mem.mp h
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (make_hit ha hb))))
    · apply Bool.or_eq_true_iff.mpr
      right
      simpa [negMask, ← Nat.xor_assoc] using make_hit ha hb
    · exact search_mem hm
  | succ d =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    rcases Nat.le_total a b with hle | hle
    · refine ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
      simp [hle,h]
    · refine ⟨b,hb,List.any_eq_true.mpr ⟨a,ha,?_⟩⟩
      rw [Nat.and_comm b a]
      simp [hle,h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem majority_search : search 232 3 [0,255,170,85,204,51,240,15] = false := by
  decide

private def threePoint (r : Nat) : rows 3 := fun i => r.testBit i

private def smallBits (f : BF (rows 3)) : BitVec 8 :=
  BitVec.ofBoolListLE [f (threePoint 0), f (threePoint 1), f (threePoint 2), f (threePoint 3),
    f (threePoint 4), f (threePoint 5), f (threePoint 6), f (threePoint 7)]

private theorem smallBits_get (f : BF (rows 3)) (i : Nat) (hi : i < 8) :
    (smallBits f).getLsbD i = f (threePoint i) := by
  rw [smallBits, BitVec.getLsbD_ofBoolListLE]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | _ + 8 => omega

def smallMask (f : BF (rows 3)) : Nat := (smallBits f).toNat

private theorem smallMask_and (a b : BF (rows 3)) :
    smallMask (both a b) = smallMask a &&& smallMask b := by
  change (smallBits (both a b)).toNat = (smallBits a).toNat &&& (smallBits b).toNat
  rw [← BitVec.toNat_and]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [smallBits_get _ _ hi, both]

private theorem smallMask_neg (a : BF (rows 3)) : smallMask (neg a) = negMask (smallMask a) := by
  change (smallBits (neg a)).toNat = (255 : BitVec 8).toNat ^^^ (smallBits a).toNat
  rw [← BitVec.toNat_xor]
  congr 1
  rw [show (255 : BitVec 8) = BitVec.allOnes 8 by decide, BitVec.allOnes_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, smallBits_get _ _ hi, smallBits_get _ _ hi]
  simp [neg, hi]

private theorem smallMask_lift {P : Pool (rows 3)} {xs : List Nat} {f : BF (rows 3)}
    (hf : Av P f) (hc : 0 ∈ xs ∧ 255 ∈ xs)
    (hp : ∀ g, P g → smallMask g ∈ xs ∧ negMask (smallMask g) ∈ xs) : smallMask f ∈ xs := by
  cases hf with
  | const b => cases b <;> first | exact hc.1 | exact hc.2
  | pos h => exact (hp _ h).1
  | minus h => rw [smallMask_neg]; exact (hp _ h).2

private theorem smallMask_search {P : Pool (rows 3)} {k : Nat} {f : BF (rows 3)}
    (hr : Reach P k f) (xs : List Nat) (hc : 0 ∈ xs ∧ 255 ∈ xs)
    (hp : ∀ g, P g → smallMask g ∈ xs ∧ negMask (smallMask g) ∈ xs) :
    search (smallMask f) k xs = true := by
  induction hr generalizing xs with
  | done hf => exact search_mem (smallMask_lift hf hc hp)
  | @gate P k a b f ha hb _ ih =>
    apply search_gate (smallMask_lift ha hc hp) (smallMask_lift hb hc hp)
    apply ih
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc.2)⟩
    · intro g hg
      rcases hg with old | rfl
      · obtain ⟨h₁,h₂⟩ := hp g old
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)⟩
      · rw [smallMask_and]
        exact ⟨by simp, by simp⟩

private theorem smallBudget {α : Type} {P : Pool α} {k t : Nat} {f : BF α}
    (h : Reach P k f) (hle : k ≤ t) : Reach P t f := by
  induction h generalizing t with
  | done ha => exact .done ha
  | gate ha hb _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .gate ha hb (ih (by omega))

theorem majority_signed_lower {f : BF (rows 3)} (k : Nat)
    (h : Reach (inputs 3) k f) (hmask : smallMask f = 232) : 4 ≤ k := by
  by_cases hk : 4 ≤ k
  · exact hk
  exfalso
  have hthree := smallBudget h (t := 3) (by omega)
  have hs := smallMask_search hthree [0,255,170,85,204,51,240,15] (by decide) (by
    rintro g ⟨i, rfl⟩
    exact (by decide : ∀ i : Fin 3, smallMask (fun x => x i) ∈ [0,255,170,85,204,51,240,15] ∧
      negMask (smallMask (fun x => x i)) ∈ [0,255,170,85,204,51,240,15]) i)
  rw [hmask] at hs
  rw [majority_search] at hs
  contradiction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private def wread {α} (w : α → List Bool) (i : ℕ) : BF α := fun x => (w x).getD i false
private def step (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def emit {α} (w : α → List Bool) (g : Gate) : BF α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
def gateCost (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1
def binaryCost : List Gate → ℕ | [] => 0 | g :: gs => binaryCost gs + gateCost g
private theorem avNeg {α} {P : Pool α} {a : BF α} (h : Av P a) : Av P (neg a) := by
  cases h with
  | const b => exact Av.const (!b)
  | pos h => exact Av.minus h
  | @minus f h =>
    rw [show neg (neg f) = f by funext x; simp [neg]]
    exact Av.pos h
private theorem avExtend {α} {P : Pool α} {a b : BF α} (h : Av P a) : Av (add P b) a := by
  cases h with
  | const b => exact Av.const b
  | pos h => exact Av.pos (Or.inl h)
  | minus h => exact Av.minus (Or.inl h)
private theorem knownAnd {α} {P : Pool α} (a b : BF α) : Av (add P (both a b)) (both a b) := Av.pos (Or.inr rfl)
private theorem knownOr {α} {P : Pool α} (a b : BF α) : Av (add P (both (neg a) (neg b))) (fun x => a x || b x) := by
  have h := avNeg (knownAnd (P:=P) (neg a) (neg b))
  rw [show (fun x => a x || b x) = neg (both (neg a) (neg b)) by funext x; simp [both,neg]]
  exact h
private theorem appendAv {α} {P : Pool α} (w : α → List Bool) (m : ℕ) (hl : ∀ x, (w x).length = m)
    (hw : ∀ i, Av P (wread w i)) (v : BF α) (hv : Av P v) (i : ℕ) : Av P (wread (fun x => w x ++ [v x]) i) := by
  by_cases hi : i < m
  · have he : wread (fun x => w x ++ [v x]) i = wread w i := by
      funext x; exact List.getD_append _ _ _ _ (by simpa only [hl] using hi)
    rw [he]; exact hw i
  · by_cases heq : i = m
    · subst i
      have he : wread (fun x => w x ++ [v x]) m = v := by
        funext x; simp [wread,List.getD_append_right,hl]
      rw [he]; exact hv
    · have he : wread (fun x => w x ++ [v x]) i = (fun _ => false) := by
        funext x; exact List.getD_eq_default _ _ (by simp [hl]; omega)
      rw [he]; exact Av.const false
private theorem classify {α} {P : Pool α} (w : α → List Bool) (hw : ∀ i, Av P (wread w i))
    (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    (gateCost g = 0 ∧ Av P (emit w g)) ∨ (gateCost g = 1 ∧ ∃ a b, Av P a ∧ Av P b ∧ Av (add P (both a b)) (emit w g)) := by
  rcases g with ⟨op,ins⟩
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  rcases hop with rfl|rfl|rfl
  · right; refine ⟨rfl,?_⟩
    cases ins with
    | nil => exact ⟨fun _=>true,fun _=>true,Av.const true,Av.const true,Av.const true⟩
    | cons i rest => cases rest with
      | nil => exact ⟨wread w i,fun _=>true,hw i,Av.const true,by rw [show emit w ⟨.and,[i]⟩ = wread w i by funext x; simp [emit,GateOp.eval,wread]]; exact avExtend (hw i)⟩
      | cons j more => cases more with
        | nil => exact ⟨wread w i,wread w j,hw i,hw j,by rw [show emit w ⟨.and,[i,j]⟩ = both (wread w i) (wread w j) by funext x; simp [emit,GateOp.eval,wread,both]]; exact knownAnd _ _⟩
        | cons a b => simp at hlen
  · right; refine ⟨rfl,?_⟩
    cases ins with
    | nil => exact ⟨fun _=>false,fun _=>false,Av.const false,Av.const false,Av.const false⟩
    | cons i rest => cases rest with
      | nil => exact ⟨wread w i,fun _=>true,hw i,Av.const true,by rw [show emit w ⟨.or,[i]⟩ = wread w i by funext x; simp [emit,GateOp.eval,wread]]; exact avExtend (hw i)⟩
      | cons j more => cases more with
        | nil => exact ⟨neg (wread w i),neg (wread w j),avNeg (hw i),avNeg (hw j),by rw [show emit w ⟨.or,[i,j]⟩ = (fun x => wread w i x || wread w j x) by funext x; simp [emit,GateOp.eval,wread]]; exact knownOr _ _⟩
        | cons a b => simp at hlen
  · left; refine ⟨rfl,?_⟩
    cases ins with
    | nil => exact Av.const true
    | cons i rest => exact avNeg (hw i)
private theorem consume {α} (gs : List Gate) (o : ℕ) (hf : FanInTwo ⟨gs,o⟩) (P : Pool α)
    (w : α → List Bool) (m : ℕ) (hl : ∀ x, (w x).length = m) (hw : ∀ i, Av P (wread w i)) :
    Reach P (binaryCost gs) (fun x => (gs.foldl step (w x)).getD o false) := by
  induction gs generalizing P w m with
  | nil => exact Reach.done (hw o)
  | cons g gs ih =>
    have hg := hf g (by simp)
    have ht : FanInTwo ⟨gs,o⟩ := fun a ha => hf a (List.mem_cons_of_mem g ha)
    have hn : ∀ x, (step (w x) g).length = m+1 := by intro x; simp [step,hl]
    rcases classify w hw g hg.1 hg.2 with ⟨hc,hv⟩|⟨hc,a,b,ha,hb,hv⟩
    · simp only [binaryCost,hc,Nat.add_zero,List.foldl_cons]
      exact ih ht P _ (m+1) hn (appendAv w m hl hw _ hv)
    · simp only [binaryCost,hc,List.foldl_cons]
      exact Reach.gate ha hb (ih ht (add P (both a b)) _ (m+1) hn (appendAv w m hl (fun i=> avExtend (hw i)) _ hv))
theorem circuit_reach {n} (C : Circuit) (h : FanInTwo C) :
    Reach (inputs n) (binaryCost C.gates) (fun x => C.eval (List.ofFn x)) := by
  apply consume C.gates C.output h (inputs n) (fun x=>List.ofFn x) n (by simp)
  intro i
  by_cases hi : i < n
  · apply Av.pos; refine ⟨⟨i,hi⟩,?_⟩; funext x; simp [wread,List.getD_eq_getElem,hi]
  · have he : wread (fun x : rows n => List.ofFn x) i = fun _=>false := by
      funext x; exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
    rw [he]; exact Av.const false
theorem cost_le (gs : List Gate) : binaryCost gs ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih => cases g with | mk op ins => cases op <;> simp [binaryCost,gateCost] <;> omega
theorem eq_monotone (C : Circuit) (h : FanInTwo C) (eq : binaryCost C.gates = C.size) : Monotone2 C := by
  have hn (gs : List Gate) (hs : binaryCost gs = gs.length) : ∀ g ∈ gs, g.op ≠ .not := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have t := cost_le gs
      have c : gateCost g ≤ 1 := by cases g with | mk op ins => cases op <;> simp [gateCost]
      simp only [binaryCost,List.length_cons] at hs
      have hc : gateCost g = 1 := by omega
      intro a ha haN
      rcases List.mem_cons.mp ha with rfl|ha
      · simp [gateCost,haN] at hc
      · exact ih (by omega) a ha haN
  intro g hg
  have hnot := hn _ eq g hg
  obtain ⟨hop,hl⟩ := h g hg
  change g.op = .and ∨ g.op = .or ∨ g.op = .not at hop
  exact ⟨hop.elim Or.inl (fun z => z.elim Or.inr (fun e => (hnot e).elim)), hl⟩
theorem size_bridge {n} {f : BF (rows n)} {s : ℕ} (h : HasCircuitSize n f s) :
    ∃ k ≤ s, Reach (inputs n) k f ∧ (k = s → ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x) := by
  obtain ⟨C,hops,hs,he⟩ := h
  have le := Nat.le_trans (cost_le C.gates) hs
  refine ⟨binaryCost C.gates,le,?_,?_⟩
  · rw [← funext he]; exact circuit_reach C hops
  · intro e; exact ⟨C,eq_monotone C hops (by change binaryCost C.gates = C.gates.length; have := cost_le C.gates; change C.gates.length ≤ s at hs; omega),hs,he⟩

namespace Numeric

abbrev D (n : Nat) := Fin (2^n)
def bit {n : Nat} (j : Fin n) (r : D n) := r.val.testBit j.val
def pool (n : Nat) : Pool (D n) := fun f => ∃ j : Fin n, f = bit j
def mask (n v : Nat) (r : D n) := v.testBit r.val
def insertBit (n i : Nat) (b : Bool) (r : D n) : D (n+1) :=
  ⟨((r.val / 2^i) * 2^(i+1) + r.val % 2^i + (if b then 2^i else 0)) % 2^(n+1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def cols {n : Nat} (t : Bool → D n → D (n+1)) :=
  ∀ j : Fin (n+1), (∀ b r, bit j (t b r) = b) ∨
    ∃ k : Fin n, ∀ b r, bit j (t b r) = bit k r
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem colmap {n : Nat} {t : Bool → D n → D (n+1)} (ht : cols t) (b : Bool)
    (g : BF (D (n+1))) (hg : pool (n+1) g) : Av (pool n) (g ∘ t b) := by
  obtain ⟨j,rfl⟩ := hg
  rcases ht j with h|⟨k,h⟩
  · rw [show bit j ∘ t b = fun _ => b from funext (h b)]
    exact .const b
  · exact .pos ⟨k,funext (h b)⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem coltype {n : Nat} {t : Bool → D n → D (n+1)} (ht : cols t)
    (g : BF (D (n+1))) (hg : pool (n+1) g) : Stable t g ∨ ∀ b, Const (g ∘ t b) := by
  obtain ⟨j,rfl⟩ := hg
  rcases ht j with h|⟨k,h⟩
  · exact .inr (fun b => ⟨b,funext (h b)⟩)
  · exact .inl (funext (fun r => (h false r).trans (h true r).symm))
def evalRow (n : Nat) (r : D n) (j : Fin n) := bit j r
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem fromBoolean {n k : Nat} (f : BF (rows n)) (h : Reach (inputs n) k f) :
    Reach (pool n) k (f ∘ evalRow n) := by
  apply transfer _ h
  rintro _ ⟨i,rfl⟩
  exact .pos ⟨i,rfl⟩
private def index3 (x : rows 3) : D 3 :=
  ⟨((if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)) % 8, by omega⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem majority (k : Nat) (h : Reach (pool 3) k (mask 3 232)) : 4 ≤ k := by
  have hr := transfer index3 (Q := inputs 3) h (by
    rintro g ⟨j,rfl⟩
    apply Av.pos
    refine ⟨j,?_⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl <;> funext x <;> cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp [bit,index3,ha,hb,hc] <;> decide)
  exact majority_signed_lower k hr (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_59528 (s : Nat) (h : Reach (pool 4) s (mask 4 59528)) : 5 ≤ s := by
  have hcol : cols (insertBit 3 2) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 3 2) (mask 4 59528) := fun eq => (by decide : mask 4 59528 ((insertBit 3 2) false 5) ≠ mask 4 59528 ((insertBit 3 2) true 5)) (congrFun eq 5)
  have e1 : mask 4 59528 ∘ (insertBit 3 2) true = mask 3 232 := funext (by decide : ∀ r : D 3, mask 4 59528 ((insertBit 3 2) true r) = mask 3 232 r)
  have nc1 : ¬ Const (mask 4 59528 ∘ (insertBit 3 2) true) := by
    rw [e1]; rintro ⟨val,eq⟩
    exact (by decide : mask 3 232 0 ≠ mask 3 232 7) ((congrFun eq 0).trans (congrFun eq 7).symm)
  obtain ⟨k,hk,hr⟩ := single_save (insertBit 3 2) true _ (pool 3) _ _ h (colmap hcol true) (fun g hg => (coltype hcol g hg).imp_right (fun hh => hh true)) hd nc1
  rw [e1] at hr
  have := majority k hr
  omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_59592 (s : Nat) (h : Reach (pool 4) s (mask 4 59592)) : 5 ≤ s := by
  have hcol : cols (insertBit 3 3) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 3 3) (mask 4 59592) := fun eq => (by decide : mask 4 59592 ((insertBit 3 3) false 5) ≠ mask 4 59592 ((insertBit 3 3) true 5)) (congrFun eq 5)
  have e1 : mask 4 59592 ∘ (insertBit 3 3) true = mask 3 232 := funext (by decide : ∀ r : D 3, mask 4 59592 ((insertBit 3 3) true r) = mask 3 232 r)
  have nc1 : ¬ Const (mask 4 59592 ∘ (insertBit 3 3) true) := by
    rw [e1]; rintro ⟨val,eq⟩
    exact (by decide : mask 3 232 0 ≠ mask 3 232 7) ((congrFun eq 0).trans (congrFun eq 7).symm)
  obtain ⟨k,hk,hr⟩ := single_save (insertBit 3 3) true _ (pool 3) _ _ h (colmap hcol true) (fun g hg => (coltype hcol g hg).imp_right (fun hh => hh true)) hd nc1
  rw [e1] at hr
  have := majority k hr
  omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_3905480840 (s : Nat) (h : Reach (pool 5) s (mask 5 3905480840)) : 7 ≤ s := by
  have hcol : cols (insertBit 4 4) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 4 4) (mask 5 3905480840) := fun eq => (by decide : mask 5 3905480840 ((insertBit 4 4) false 6) ≠ mask 5 3905480840 ((insertBit 4 4) true 6)) (congrFun eq 6)
  have e0 : mask 5 3905480840 ∘ (insertBit 4 4) false = mask 4 59528 := funext (by decide : ∀ r : D 4, mask 5 3905480840 ((insertBit 4 4) false r) = mask 4 59528 r)
  have nc0 : ¬ Const (mask 5 3905480840 ∘ (insertBit 4 4) false) := by
    rw [e0]; rintro ⟨val,eq⟩
    exact (by decide : mask 4 59528 0 ≠ mask 4 59528 15) ((congrFun eq 0).trans (congrFun eq 15).symm)
  have e1 : mask 5 3905480840 ∘ (insertBit 4 4) true = mask 4 59592 := funext (by decide : ∀ r : D 4, mask 5 3905480840 ((insertBit 4 4) true r) = mask 4 59592 r)
  have nc1 : ¬ Const (mask 5 3905480840 ∘ (insertBit 4 4) true) := by
    rw [e1]; rintro ⟨val,eq⟩
    exact (by decide : mask 4 59592 0 ≠ mask 4 59592 15) ((congrFun eq 0).trans (congrFun eq 15).symm)
  obtain ⟨b,k,hk,hr⟩ := double_save (insertBit 4 4) _ (fun _ => pool 4) _ _ h (colmap hcol) (coltype hcol) hd (by intro b; cases b <;> first | exact nc0 | exact nc1)
  cases b
  · rw [e0] at hr
    have := lower_4_59528 k hr
    omega
  · rw [e1] at hr
    have := lower_4_59592 k hr
    omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_16773912486855895176 (s : Nat) (h : Reach (pool 6) s (mask 6 16773912486855895176)) : 8 ≤ s := by
  have hcol : cols (insertBit 5 4) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 5 4) (mask 6 16773912486855895176) := fun eq => (by decide : mask 6 16773912486855895176 ((insertBit 5 4) false 22) ≠ mask 6 16773912486855895176 ((insertBit 5 4) true 22)) (congrFun eq 22)
  have e1 : mask 6 16773912486855895176 ∘ (insertBit 5 4) true = mask 5 3905480840 := funext (by decide : ∀ r : D 5, mask 6 16773912486855895176 ((insertBit 5 4) true r) = mask 5 3905480840 r)
  have nc1 : ¬ Const (mask 6 16773912486855895176 ∘ (insertBit 5 4) true) := by
    rw [e1]; rintro ⟨val,eq⟩
    exact (by decide : mask 5 3905480840 0 ≠ mask 5 3905480840 31) ((congrFun eq 0).trans (congrFun eq 31).symm)
  obtain ⟨k,hk,hr⟩ := single_save (insertBit 5 4) true _ (pool 5) _ _ h (colmap hcol true) (fun g hg => (coltype hcol g hg).imp_right (fun hh => hh true)) hd nc1
  rw [e1] at hr
  have := lower_5_3905480840 k hr
  omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_16918027949843212424 (s : Nat) (h : Reach (pool 6) s (mask 6 16918027949843212424)) : 8 ≤ s := by
  have hcol : cols (insertBit 5 4) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 5 4) (mask 6 16918027949843212424) := fun eq => (by decide : mask 6 16918027949843212424 ((insertBit 5 4) false 9) ≠ mask 6 16918027949843212424 ((insertBit 5 4) true 9)) (congrFun eq 9)
  have e0 : mask 6 16918027949843212424 ∘ (insertBit 5 4) false = mask 5 3905480840 := funext (by decide : ∀ r : D 5, mask 6 16918027949843212424 ((insertBit 5 4) false r) = mask 5 3905480840 r)
  have nc0 : ¬ Const (mask 6 16918027949843212424 ∘ (insertBit 5 4) false) := by
    rw [e0]; rintro ⟨val,eq⟩
    exact (by decide : mask 5 3905480840 0 ≠ mask 5 3905480840 31) ((congrFun eq 0).trans (congrFun eq 31).symm)
  obtain ⟨k,hk,hr⟩ := single_save (insertBit 5 4) false _ (pool 5) _ _ h (colmap hcol false) (fun g hg => (coltype hcol g hg).imp_right (fun hh => hh false)) hd nc0
  rw [e0] at hr
  have := lower_5_3905480840 k hr
  omega
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem lower_7_312082531822081235382759040680234379400 (s : Nat) (h : Reach (pool 7) s (mask 7 312082531822081235382759040680234379400)) : 10 ≤ s := by
  have hcol : cols (insertBit 6 4) := by unfold cols; decide
  have hd : ¬ Stable (insertBit 6 4) (mask 7 312082531822081235382759040680234379400) := fun eq => (by decide : mask 7 312082531822081235382759040680234379400 ((insertBit 6 4) false 25) ≠ mask 7 312082531822081235382759040680234379400 ((insertBit 6 4) true 25)) (congrFun eq 25)
  have e0 : mask 7 312082531822081235382759040680234379400 ∘ (insertBit 6 4) false = mask 6 16773912486855895176 := funext (by decide : ∀ r : D 6, mask 7 312082531822081235382759040680234379400 ((insertBit 6 4) false r) = mask 6 16773912486855895176 r)
  have nc0 : ¬ Const (mask 7 312082531822081235382759040680234379400 ∘ (insertBit 6 4) false) := by
    rw [e0]; rintro ⟨val,eq⟩
    exact (by decide : mask 6 16773912486855895176 0 ≠ mask 6 16773912486855895176 63) ((congrFun eq 0).trans (congrFun eq 63).symm)
  have e1 : mask 7 312082531822081235382759040680234379400 ∘ (insertBit 6 4) true = mask 6 16918027949843212424 := funext (by decide : ∀ r : D 6, mask 7 312082531822081235382759040680234379400 ((insertBit 6 4) true r) = mask 6 16918027949843212424 r)
  have nc1 : ¬ Const (mask 7 312082531822081235382759040680234379400 ∘ (insertBit 6 4) true) := by
    rw [e1]; rintro ⟨val,eq⟩
    exact (by decide : mask 6 16918027949843212424 0 ≠ mask 6 16918027949843212424 63) ((congrFun eq 0).trans (congrFun eq 63).symm)
  obtain ⟨b,k,hk,hr⟩ := double_save (insertBit 6 4) _ (fun _ => pool 6) _ _ h (colmap hcol) (coltype hcol) hd (by intro b; cases b <;> first | exact nc0 | exact nc1)
  cases b
  · rw [e0] at hr
    have := lower_6_16773912486855895176 k hr
    omega
  · rw [e1] at hr
    have := lower_6_16918027949843212424 k hr
    omega

end Numeric

def deskTab (x : rows 7) : Bool :=
  (312082531822081235382759040680234379400 : Nat).testBit (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem signed_floor (k : Nat) (h : Reach (inputs 7) k deskTab) : 10 ≤ k := by
  have hr := Numeric.fromBoolean deskTab h
  have he : deskTab ∘ Numeric.evalRow 7 = Numeric.mask 7 312082531822081235382759040680234379400 :=
    funext (by decide : ∀ r : Fin 128, deskTab (Numeric.evalRow 7 r) = Numeric.mask 7 312082531822081235382759040680234379400 r)
  rw [he] at hr
  exact Numeric.lower_7_312082531822081235382759040680234379400 k hr

end Signed

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [12, 16]⟩], 17⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822081235382759040680234379400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  refine ⟨witness, ?_, by decide, by decide⟩
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_114778

open PEqualNP.Outside.L_meta_114778
theorem PEqualNP.Outside.L_meta_114778 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822081235382759040680234379400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822081235382759040680234379400 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  by_cases hlarge : 11 ≤ s
  · obtain ⟨C, hmono, hsize, hcomp⟩ := upper
    exact ⟨C, hmono, hsize.trans hlarge, hcomp⟩
  · obtain ⟨k, hbudget, hreach, finish⟩ := Signed.size_bridge hs
    have hfloor := Signed.signed_floor k hreach
    exact finish (by omega)
