import Mathlib

/-!
# The squarefree counting conjecture in OEIS A401850

Published by Khaled Albasha (@khaledm115). Proof developed and formalized with
OpenAI ChatGPT / Codex. The original question is due to
Mahmoud Elgamal (A401850, revision 16).
We count ordered pairs as in the entry's reference program. Each unordered
triangle has six ordered pairs. Our main equality is exact before division.
-/

namespace A401850
abbrev V := ℤ × ℤ × ℤ

def len (u : V) := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2
def dot (u v : V) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : V) : V :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def Q (x y : ℤ) := x^2+x*y+y^2
def Good (n : ℤ) (u v : V) := len u = 2*n ∧ len v = 2*n ∧ dot u v = -n
abbrev Pairs (n : ℤ) := {p : V × V // Good n p.1 p.2}
abbrev Hex (n : ℤ) := {p : ℤ × ℤ // Q p.1 p.2 = n}
abbrev Signs := Bool × Bool × Bool

private theorem minor {n x y a b c d : ℤ}
    (hu : x^2 + a^2 + b^2 = 2*n) (hv : y^2 + c^2 + d^2 = 2*n)
    (hd : x*y + a*c + b*d = -n) :
    (a*d-b*c)^2 = n*(3*n-2*Q x y) := by
  unfold Q
  linear_combination (c^2+d^2)*hu + (2*n-x^2)*hv - (a*c+b*d-n-x*y)*hd

private theorem small {n t : ℤ} (hn : 0 < n) (hs : Squarefree n)
    (h : n ∣ t^2) (hb : t^2 ≤ 3*n^2) : t = 0 ∨ t = n ∨ t = -n := by
  obtain ⟨k,rfl⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h
  rw [mul_pow, mul_comm 3] at hb
  have hk : k^2 ≤ 3 := le_of_mul_le_mul_left hb (by positivity)
  have hlo : -2 < k := by nlinarith
  have hhi : k < 2 := by nlinarith
  interval_cases k <;> simp

private theorem signs {n : ℤ} (hn : 0 < n) (hs : Squarefree n)
    {i j k : ℤ} (h : i^2 + j^2 + k^2 = 3*n^2)
    (hi : n ∣ i^2) (hj : n ∣ j^2) (hk : n ∣ k^2) : i = n ∨ i = -n := by
  have b : ∀ t : ℤ, n ∣ t^2 → t^2 ≤ 3*n^2 → t^2 ≤ n^2 := by
    intro t ht hb
    rcases small hn hs ht hb with rfl | rfl | rfl <;> nlinarith
  have bj := b j hj (by nlinarith [sq_nonneg i, sq_nonneg k])
  have bk := b k hk (by nlinarith [sq_nonneg i, sq_nonneg j])
  exact (small hn hs hi (by nlinarith [sq_nonneg j, sq_nonneg k])).resolve_left
    (by intro hi0; subst i; nlinarith)

private theorem dataOfPair {n : ℤ} (hn : 0 < n) (hs : Squarefree n)
    {u v : V} (h : Good n u v) :
    let w := cross u v
    Q u.1 v.1 = n ∧ (w.1 = n ∨ w.1 = -n) ∧
      (w.2.1 = n ∨ w.2.1 = -n) ∧ (w.2.2 = n ∨ w.2.2 = -n) := by
  obtain ⟨x,a,b⟩ := u
  obtain ⟨y,c,d⟩ := v
  obtain ⟨hu,hv,hd⟩ := h
  simp only [len,dot] at hu hv hd
  simp only [cross]
  have e := minor hu hv hd
  have di : n ∣ (a*d-b*c)^2 := ⟨_,e⟩
  have dj : n ∣ (b*y-x*d)^2 :=
    ⟨3*n - 2*Q a c, minor (by linarith) (by linarith) (by linarith)⟩
  have dk : n ∣ (x*c-a*y)^2 :=
    ⟨3*n - 2*Q b d, minor (by linarith) (by linarith) (by linarith)⟩
  have H : (a*d-b*c)^2 + (b*y-x*d)^2 + (x*c-a*y)^2 = 3*n^2 := by
    linear_combination (y^2+c^2+d^2)*hu + (2*n)*hv - (x*y+a*c+b*d-n)*hd
  have hi := signs hn hs H di dj dk
  refine ⟨?_,hi,signs hn hs (by linarith) dj dk di,signs hn hs (by linarith) dk di dj⟩
  have hsq : (a*d-b*c)^2 = n^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hi
  apply mul_left_cancel₀ hn.ne'
  linarith

private theorem recover {n : ℤ} {u v : V} (h : Good n u v) :
    let w := cross u v
    dot w u = 0 ∧ w.2.1*u.2.2-w.2.2*u.2.1 = n*(2*v.1+u.1) ∧
    dot w v = 0 ∧ w.2.1*v.2.2-w.2.2*v.2.1 = -n*(2*u.1+v.1) := by
  obtain ⟨hu,hv,hd⟩ := h
  simp only [len,dot] at hu hv hd
  simp only [cross,dot]
  refine ⟨by ring, ?_, by ring, ?_⟩
  · linear_combination v.1*hu - u.1*hd
  · linear_combination -u.1*hv + v.1*hd

private theorem uniquePoint {w u v : V} (hj : w.2.1 ≠ 0)
    (hx : u.1 = v.1) (hu : dot w u = 0) (hv : dot w v = 0)
    (hh : w.2.1*u.2.2-w.2.2*u.2.1 = w.2.1*v.2.2-w.2.2*v.2.1) : u = v := by
  unfold dot at hu hv
  rw [hx] at hu
  have hp : w.2.1^2+w.2.2^2 ≠ 0 := by positivity
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · apply mul_left_cancel₀ hp
    linear_combination w.2.1*(hu-hv) - w.2.2*hh
  · apply mul_left_cancel₀ hp
    linear_combination w.2.2*(hu-hv) + w.2.1*hh

def flags (w : V) : Signs := (decide (0 < w.1), decide (0 < w.2.1), decide (0 < w.2.2))

private theorem flag_inj {n t t' : ℤ} (hn : 0 < n) (h : t = n ∨ t = -n)
    (h' : t' = n ∨ t' = -n) (hf : decide (0 < t) = decide (0 < t')) : t = t' := by
  simp only [decide_eq_decide] at hf
  omega

def encode {n : ℤ} (hn : 0 < n) (hs : Squarefree n) (p : Pairs n) : Hex n × Signs :=
  (⟨(p.val.1.1,p.val.2.1),(dataOfPair hn hs p.property).1⟩, flags (cross p.val.1 p.val.2))

private theorem inject {n : ℤ} (hn : 0 < n) (hs : Squarefree n) :
    Function.Injective (encode hn hs) := by
  rintro ⟨⟨u,v⟩,h⟩ ⟨⟨u',v'⟩,h'⟩ he
  change Good n u v at h
  change Good n u' v' at h'
  have hc := congrArg (fun z : Hex n × Signs => z.1.val) he
  have hf := congrArg Prod.snd he
  change (u.1,v.1) = (u'.1,v'.1) at hc
  change flags (cross u v) = flags (cross u' v') at hf
  simp only [flags,Prod.mk.injEq] at hf
  obtain ⟨hx,hy⟩ := Prod.mk.inj hc
  obtain ⟨_,i,j,k⟩ := dataOfPair hn hs h
  obtain ⟨_,i',j',k'⟩ := dataOfPair hn hs h'
  have hw : cross u v = cross u' v' :=
    Prod.ext (flag_inj hn i i' hf.1)
      (Prod.ext (flag_inj hn j j' hf.2.1) (flag_inj hn k k' hf.2.2))
  have hj : (cross u v).2.1 ≠ 0 := by rcases j with h1 | h1 <;> omega
  obtain ⟨a,b,c,d⟩ := recover h
  obtain ⟨a',b',c',d'⟩ := recover h'
  rw [← hw] at a' b' c' d'
  apply Subtype.ext
  exact Prod.ext (uniquePoint hj hx a a' (by rw [b,b',hx,hy]))
    (uniquePoint hj hy c c' (by rw [d,d',hx,hy]))

private theorem onto {n : ℤ} (hn : 0 < n) (hs : Squarefree n) :
    Function.Surjective (encode hn hs) := by
  rintro ⟨⟨⟨x,y⟩,h⟩,i,j,k⟩
  change x^2+x*y+y^2 = n at h
  let z := -x-y
  suffices H : ∃ u v : V, Good n u v ∧ u.1 = x ∧ v.1 = y ∧
      flags (cross u v) = (i,j,k) by
    obtain ⟨u,v,hu,hx,hy,hf⟩ := H
    exact ⟨⟨(u,v),hu⟩,Prod.ext (Subtype.ext (Prod.ext hx hy)) hf⟩
  have aux : ∀ a b c d : ℤ,
      Good n (x,a,b) (y,c,d) →
      a*d-b*c = (if i then n else -n) →
      b*y-x*d = (if j then n else -n) →
      x*c-a*y = (if k then n else -n) →
      ∃ u v : V, Good n u v ∧ u.1 = x ∧ v.1 = y ∧ flags (cross u v) = (i,j,k) := by
    intro a b c d hg h1 h2 h3
    refine ⟨(x,a,b),(y,c,d),hg,rfl,rfl,?_⟩
    simp only [flags,cross,h1,h2,h3]
    cases i <;> cases j <;> cases k <;> simp [hn,hn.le]
  cases i <;> cases j <;> cases k
  · apply aux y z z x
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux z (-y) x (-z)
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux (-z) y (-x) z
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux (-y) (-z) (-z) (-x)
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux (-z) (-y) (-x) (-z)
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux (-y) z (-z) x
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux y (-z) z (-x)
    all_goals
      simp only [Good,len,dot,z,Bool.false_eq_true,if_false,if_true]
      (repeat' apply And.intro) <;> nlinarith
  · apply aux z y x z
    all_goals
      simp only [Good,len,dot,z,if_true]
      (repeat' apply And.intro) <;> nlinarith

/-- The bijection before dividing out the orderings of the vertices. -/
theorem ordered_count {n : ℤ} (hn : 0 < n) (hs : Squarefree n) :
    Nat.card (Pairs n) = 8 * Nat.card (Hex n) := by
  rw [Nat.card_eq_of_bijective (encode hn hs) ⟨inject hn hs,onto hn hs⟩, Nat.card_prod]
  have h : Nat.card Signs = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [h,mul_comm]

/-- Finiteness of the hexagonal shell, including for n not squarefree. -/
theorem finite_hex (n : ℤ) : Finite (Hex n) := by
  let I := Set.Icc (-(2*n+1)) (2*n+1)
  have bd (p : Hex n) : p.val.1 ∈ I ∧ p.val.2 ∈ I := by
    obtain ⟨⟨x,y⟩,h⟩ := p
    change x^2+x*y+y^2 = n at h
    change (- (2*n+1) ≤ x ∧ x ≤ 2*n+1) ∧ (- (2*n+1) ≤ y ∧ y ≤ 2*n+1)
    have he : x^2 + y^2 + (x+y)^2 = 2*n := by linarith
    have bx : x^2 ≤ 2*n := by nlinarith [sq_nonneg y,sq_nonneg (x+y)]
    have by' : y^2 ≤ 2*n := by nlinarith [sq_nonneg x,sq_nonneg (x+y)]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1),
      sq_nonneg (y-1),sq_nonneg (y+1)]
  let f : Hex n → I × I := fun p => (⟨p.val.1,(bd p).1⟩,⟨p.val.2,(bd p).2⟩)
  have : Finite I := Set.finite_Icc _ _
  apply Finite.of_injective f
  intro p q e
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e))

abbrev Sector (n : ℤ) := {p : ℤ × ℤ // Q p.1 p.2 = n ∧ 0 < p.1 ∧ p.2 ≤ 0}

private theorem rotateQ (x y : ℤ) : Q y (-x-y) = Q x y ∧ Q (-x-y) x = Q x y := by
  unfold Q
  constructor <;> ring

private def spread {n : ℤ} (p : Fin 3 × Sector n) : Hex n :=
  let x := p.2.val.1
  let y := p.2.val.2
  if p.1 = 0 then ⟨(x,y),p.2.property.1⟩
  else if p.1 = 1 then ⟨(y,-x-y),(rotateQ x y).1.trans p.2.property.1⟩
  else ⟨(-x-y,x),(rotateQ x y).2.trans p.2.property.1⟩

private theorem spread_bij {n : ℤ} (hn : 0 < n) :
    Function.Bijective (spread (n := n)) := by
  constructor
  · rintro ⟨i,⟨⟨x,y⟩,h⟩⟩ ⟨j,⟨⟨a,b⟩,g⟩⟩ e
    change Q x y = n ∧ 0 < x ∧ y ≤ 0 at h
    change Q a b = n ∧ 0 < a ∧ b ≤ 0 at g
    have ee := congrArg Subtype.val e
    fin_cases i <;> fin_cases j <;> simp [spread] at ee ⊢ <;> omega
  · rintro ⟨⟨x,y⟩,h⟩
    change Q x y = n at h
    have nz : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! e
      simp [Q,e.1,e.2] at h
      omega
    by_cases h0 : 0 < x ∧ y ≤ 0
    · exact ⟨(0,⟨(x,y),h,h0⟩),rfl⟩
    by_cases h1 : 0 < y ∧ -x-y ≤ 0
    · refine ⟨(2,⟨(y,-x-y),(rotateQ x y).1.trans h,h1⟩),?_⟩
      apply Subtype.ext
      simp [spread]
      omega
    · refine ⟨(1,⟨(-x-y,x),(rotateQ x y).2.trans h,by change 0 < -x-y ∧ x ≤ 0; omega⟩),?_⟩
      apply Subtype.ext
      simp [spread]

theorem triple {n : ℤ} (hn : 0 < n) : Nat.card (Hex n) = 3 * Nat.card (Sector n) := by
  rw [← Nat.card_eq_of_bijective _ (spread_bij hn),Nat.card_prod,Nat.card_fin]

open Finset

/-- Literal unordered triangles on the shell, centred at zero. -/
abbrev Triangles (n : ℤ) := {s : Finset V //
  s.card = 3 ∧ ∑ u ∈ s, u = 0 ∧ ∀ u ∈ s, len u = 2*n}

private theorem fromSum {n : ℤ} {u v w : V} (hu : len u = 2*n)
    (hv : len v = 2*n) (hw : len w = 2*n) (he : u+v+w = 0) : Good n u v := by
  have E : w = -(u+v) := by rw [eq_neg_iff_add_eq_zero, add_comm, he]
  rw [E] at hw
  refine ⟨hu,hv,?_⟩
  simp only [len, Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] at hu hv hw
  unfold dot
  linarith

private theorem diff {n : ℤ} (hn : 0 < n) {u v : V} (h : Good n u v) : u ≠ v := by
  rintro rfl
  have e : dot u u = len u := by unfold dot len; ring
  linarith [h.1,h.2.2]

private def forget {n : ℤ} (hn : 0 < n) (p : Pairs n) : Triangles n := by
  let u := p.val.1
  let v := p.val.2
  let w := -(u+v)
  have h : Good n u v := p.property
  have hu := h.1
  have hv := h.2.1
  have hd := h.2.2
  have hw : len w = 2*n := by
    simp only [w,len,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
    unfold len at hu hv
    unfold dot at hd
    linarith
  have huv : u ≠ v := diff hn p.property
  have huw := diff hn (fromSum hu hw hv (by unfold w; abel))
  have hvw := diff hn (fromSum hv hw hu (by unfold w; abel))
  refine ⟨{u,v,w},card_eq_three.mpr ⟨u,v,w,huv,huw,hvw,rfl⟩,?_,?_⟩
  · rw [sum_insert (by simp [huv,huw]),sum_insert (by simp [hvw]),sum_singleton]
    unfold w
    abel
  · simp [hu,hv,hw]

private theorem pick {n : ℤ} (hn : 0 < n) (s : Triangles n) (q : ↥s.val.offDiag) :
    ∃ p : Pairs n, p.val = q.val ∧ forget hn p = s := by
  obtain ⟨⟨u,v⟩,hq⟩ := q
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp hq
  change u ∈ s.val at hu
  change v ∈ s.val at hv
  change u ≠ v at hne
  have hv' : v ∈ s.val.erase u := mem_erase.mpr ⟨hne.symm,hv⟩
  have hc : ((s.val.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem hv',card_erase_of_mem hu,s.property.1]
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have hm : w ∈ (s.val.erase u).erase v := by simp [hw]
  have hw' := mem_of_mem_erase (mem_of_mem_erase hm)
  have hs : s.val = {u,v,w} := by
    rw [← hw,insert_erase hv',insert_erase hu]
  have he := s.property.2.1
  have hwu : w ≠ u := (mem_erase.mp (mem_of_mem_erase hm)).1
  have hwv : w ≠ v := (mem_erase.mp hm).1
  rw [hs,sum_insert (by simp [hne,hwu.symm]),sum_insert (by simp [hwv.symm]),
      sum_singleton,← add_assoc] at he
  have hl := s.property.2.2
  have hg := fromSum (hl u hu) (hl v hv) (hl w hw') he
  refine ⟨⟨(u,v),hg⟩,rfl,Subtype.ext ?_⟩
  change ({u,v,-(u+v)} : Finset V) = s.val
  have eg : w = -(u+v) := by rw [eq_neg_iff_add_eq_zero, add_comm, he]
  rw [hs,eg]

private theorem six {n : ℤ} (hn : 0 < n) (s : Triangles n) :
    Nat.card {p : Pairs n // forget hn p = s} = 6 := by
  let f : {p : Pairs n // forget hn p = s} → ↥s.val.offDiag := fun p =>
    ⟨p.val.val,by
      obtain ⟨p,hp⟩ := p
      change p.val ∈ s.val.offDiag
      rw [← hp]
      apply mem_offDiag.mpr
      exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),diff hn p.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have t := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext t)
    · intro q
      obtain ⟨p,hp,e⟩ := pick hn s q
      exact ⟨⟨p,e⟩,Subtype.ext hp⟩
  rw [Nat.card_eq_of_bijective _ hf,Nat.card_eq_fintype_card,Fintype.card_coe,
      offDiag_card,s.property.1]

theorem six_orderings {n : ℤ} (hn : 0 < n) (hf : Finite (Pairs n)) :
    Nat.card (Pairs n) = 6 * Nat.card (Triangles n) := by
  classical
  have sur : Function.Surjective (forget hn) := by
    intro s
    have hc : 0 < s.val.offDiag.card := by rw [offDiag_card,s.property.1]; decide
    obtain ⟨q,hq⟩ := card_pos.mp hc
    obtain ⟨p,_,hp⟩ := pick hn s ⟨q,hq⟩
    exact ⟨p,hp⟩
  let _ := Fintype.ofFinite (Pairs n)
  let _ := Fintype.ofSurjective (forget hn) sur
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (forget hn)),Nat.card_sigma]
  simp only [six hn]
  simp [Nat.card_eq_fintype_card,mul_comm]

/-- A401850, counting actual three-element sets. -/
noncomputable def a (n : ℕ) := Nat.card (Triangles n)
/-- A004016 in the convention of Michael Somos (OEIS, 2004). -/
noncomputable def r (n : ℕ) := Nat.card (Hex n)

theorem finite_pairs {n : ℤ} (hn : 0 < n) (hs : Squarefree n) : Finite (Pairs n) := by
  have := finite_hex n
  exact Finite.of_injective _ (inject hn hs)

/-- Exact equality after clearing the denominator in 4*A004016(n)/3. -/
theorem squarefree_formula (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    3 * a n = 4 * r n := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have hsf := Int.squarefree_natCast.mpr hs
  have h := six_orderings hp (finite_pairs hp hsf)
  rw [ordered_count hp hsf] at h
  unfold a r
  omega

end A401850
