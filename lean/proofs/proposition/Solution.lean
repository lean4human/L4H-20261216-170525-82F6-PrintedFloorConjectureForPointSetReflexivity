import Target
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Permutation

-- Three hull vertices and one interior point near each side.
private def sitesInt (i : Fin 6) : ℤ × ℤ :=
  ![(0, 0), (12, 0), (0, 12), (5, 1), (6, 5), (1, 5)] i

private def toReal (p : ℤ × ℤ) : Pt66 := (p.1, p.2)

private def sites (i : Fin 6) : Pt66 := toReal (sitesInt i)

private def detInt (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

private def deltaInt (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)

private def turnInt (a b c : ℤ × ℤ) : ℤ := detInt (deltaInt b a) (deltaInt c a)

private theorem castTurn (a b c : ℤ × ℤ) :
    (turnInt a b c : ℝ) = turn66 (toReal a) (toReal b) (toReal c) := by
  push_cast [turnInt, detInt, deltaInt, toReal, turn66]
  rfl

private theorem siteNumbersDistinct : Function.Injective sitesInt := by decide +kernel

private theorem siteTurnsNonzero :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      turnInt (sitesInt i) (sitesInt j) (sitesInt k) ≠ 0 := by decide +kernel

private theorem sitesGeneral : general66 sites := by
  constructor
  · intro i j equal
    apply siteNumbersDistinct
    apply Prod.ext
    · have h := congrArg Prod.fst equal
      change ((sitesInt i).1 : ℝ) = (sitesInt j).1 at h
      exact_mod_cast h
    · have h := congrArg Prod.snd equal
      change ((sitesInt i).2 : ℝ) = (sitesInt j).2 at h
      exact_mod_cast h
  · intro i j k hij hik hjk zero
    apply siteTurnsNonzero i j k hij hik hjk
    have h := castTurn (sitesInt i) (sitesInt j) (sitesInt k)
    change turn66 (toReal (sitesInt i)) (toReal (sitesInt j)) (toReal (sitesInt k)) = 0 at zero
    rw [zero] at h
    exact_mod_cast h

private def denInt (a b c d : ℤ × ℤ) : ℤ :=
  detInt (deltaInt b a) (deltaInt d c)

private def leftInt (a c d : ℤ × ℤ) : ℤ :=
  detInt (deltaInt c a) (deltaInt d c)

private def rightInt (a b c : ℤ × ℤ) : ℤ :=
  detInt (deltaInt c a) (deltaInt b a)

private def crosses (a b c d : ℤ × ℤ) : Bool :=
  let den := denInt a b c d
  let left := leftInt a c d * den
  let right := rightInt a b c * den
  decide (0 < left ∧ left < den * den ∧ 0 < right ∧ right < den * den)

private theorem ratioInside {x den : ℝ} (h0 : 0 < x * den)
    (h1 : x * den < den * den) : 0 < x / den ∧ x / den < 1 := by
  have nonzero : den ≠ 0 := by
    intro he
    simp [he] at h0
  have positive : 0 < den * den := h0.trans h1
  have heq : x / den = (x * den) / (den * den) := by
    field_simp
  rw [heq]
  exact ⟨div_pos h0 positive, (div_lt_iff₀ positive).mpr (by simpa using h1)⟩

-- The computed segment parameters are strictly between zero and one.
private theorem crossesOpenSegments {a b c d : ℤ × ℤ}
    (crossing : crosses a b c d = true) :
    ¬ Disjoint (openSegment ℝ (toReal a) (toReal b))
      (openSegment ℝ (toReal c) (toReal d)) := by
  have valid := of_decide_eq_true crossing
  let den : ℝ := denInt a b c d
  let l : ℝ := leftInt a c d
  let r : ℝ := rightInt a b c
  have l0 : 0 < l * den := by
    dsimp [l, den]
    exact_mod_cast valid.1
  have l1 : l * den < den * den := by
    dsimp [l, den]
    exact_mod_cast valid.2.1
  have r0 : 0 < r * den := by
    dsimp [r, den]
    exact_mod_cast valid.2.2.1
  have r1 : r * den < den * den := by
    dsimp [r, den]
    exact_mod_cast valid.2.2.2
  have hn : den ≠ 0 := by
    intro he
    simp [he] at l0
  obtain ⟨ls0, ls1⟩ := ratioInside l0 l1
  obtain ⟨rs0, rs1⟩ := ratioInside r0 r1
  have same : (1 - l / den) • toReal a + (l / den) • toReal b =
      (1 - r / den) • toReal c + (r / den) • toReal d := by
    apply Prod.ext
    · change (1 - l / den) * (a.1 : ℝ) + (l / den) * (b.1 : ℝ) =
        (1 - r / den) * (c.1 : ℝ) + (r / den) * (d.1 : ℝ)
      field_simp
      dsimp [l, r, den]
      push_cast [leftInt, rightInt, denInt, detInt, deltaInt]
      ring
    · change (1 - l / den) * (a.2 : ℝ) + (l / den) * (b.2 : ℝ) =
        (1 - r / den) * (c.2 : ℝ) + (r / den) * (d.2 : ℝ)
      field_simp
      dsimp [l, r, den]
      push_cast [leftInt, rightInt, denInt, detInt, deltaInt]
      ring
  intro disjoint
  let p : Pt66 := (1 - l / den) • toReal a + (l / den) • toReal b
  have hl : p ∈ openSegment ℝ (toReal a) (toReal b) :=
    ⟨1 - l / den, l / den, sub_pos.mpr ls1, ls0, sub_add_cancel _ _, rfl⟩
  have hr : p ∈ openSegment ℝ (toReal c) (toReal d) :=
    ⟨1 - r / den, r / den, sub_pos.mpr rs1, rs0, sub_add_cancel _ _, same.symm⟩
  exact Set.disjoint_left.mp disjoint hl hr

private def after (i : Fin 6) : Fin 6 := i + 1

private theorem afterEq (i : Fin 6) : after i = next66 i := by
  apply Fin.ext
  rfl

private def place (order : Fin 6 → Fin 6) (i : Fin 6) := sitesInt (order i)

private def signedArea (order : Fin 6 → Fin 6) : ℤ :=
  ((List.finRange 6).map fun i => detInt (place order i) (place order (after i))).sum

private def isReflex (order : Fin 6 → Fin 6) (i : Fin 6) : Bool :=
  decide (turnInt (place order i) (place order (after i))
    (place order (after (after i))) * signedArea order < 0)

private def hasPair (p : Fin 6 → Fin 6 → Bool) : Bool :=
  (List.finRange 6).any fun i => (List.finRange 6).any fun j =>
    (decide (i < j) && p i j)

private theorem hasPairSound {p : Fin 6 → Fin 6 → Bool}
    (h : hasPair p = true) : ∃ i j, i ≠ j ∧ p i j = true := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hi
  obtain ⟨hlt, hp⟩ := (Bool.and_eq_true _ _).mp hj
  exact ⟨i, j, ne_of_lt (of_decide_eq_true hlt), hp⟩

private def certificate (order : Fin 6 → Fin 6) : Bool :=
  (hasPair fun i j => crosses (place order i) (place order (after i))
    (place order j) (place order (after j))) ||
  (hasPair fun i j => isReflex order i && isReflex order j)

private def listOrder (l : List (Fin 6)) (i : Fin 6) : Fin 6 :=
  l[i.val]?.getD 0

private def ordersStartingWith (a : Fin 6) : List (List (Fin 6)) :=
  (List.finRange 6).permutations'.filter fun l => l.head? == some a

-- Group the 720 orders by their first label for kernel evaluation.
private theorem certStart0 :
    (ordersStartingWith 0).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart1 :
    (ordersStartingWith 1).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart2 :
    (ordersStartingWith 2).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart3 :
    (ordersStartingWith 3).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart4 :
    (ordersStartingWith 4).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart5 :
    (ordersStartingWith 5).all (fun l => certificate (listOrder l)) = true := by decide +kernel

private theorem certStart (a : Fin 6) :
    (ordersStartingWith a).all (fun l => certificate (listOrder l)) = true := by
  fin_cases a
  · exact certStart0
  · exact certStart1
  · exact certStart2
  · exact certStart3
  · exact certStart4
  · exact certStart5

private theorem certificateForOrder (order : Equiv.Perm (Fin 6)) :
    certificate order = true := by
  have permutation : (List.ofFn (fun i => order i)).Perm (List.finRange 6) := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_ofFn.mpr order.injective) (List.nodup_finRange 6)).mpr
    intro a
    exact ⟨fun _ => List.mem_finRange a, fun _ => List.mem_ofFn.mpr (order.surjective a)⟩
  have mem : List.ofFn (fun i => order i) ∈ ordersStartingWith (order 0) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_permutations'.mpr permutation, ?_⟩
    simp [List.ofFn_succ]
  have eq : listOrder (List.ofFn (fun i => order i)) = (fun i => order i) := by
    funext i
    unfold listOrder
    rw [List.getElem?_ofFn, dite_eq_left i.isLt]
    rfl
  have checked := List.all_eq_true.mp (certStart (order 0)) _ mem
  rw [eq] at checked
  exact checked

private theorem areaCast (order : Fin 6 → Fin 6) :
    (signedArea order : ℝ) = twiceArea66 (sites ∘ order) := by
  simp only [signedArea, twiceArea66, Fin.sum_univ_succ, List.finRange_succ,
    List.map_cons, List.map_map, List.sum_cons, Function.comp_apply, Int.cast_add, afterEq]
  simp [place, sites, turn66, detInt, toReal]

private theorem realReflex {order : Fin 6 → Fin 6} {i : Fin 6}
    (hi : isReflex order i = true) :
    turn66 ((sites ∘ order) i) ((sites ∘ order) (next66 i))
      ((sites ∘ order) (next66 (next66 i))) * twiceArea66 (sites ∘ order) < 0 := by
  have h : turnInt (place order i) (place order (after i))
      (place order (after (after i))) * signedArea order < 0 :=
    of_decide_eq_true hi
  have hcast : ((turnInt (place order i) (place order (after i))
      (place order (after (after i))) : ℤ) : ℝ) * (signedArea order : ℝ) < 0 := by
    exact_mod_cast h
  rw [castTurn, areaCast, afterEq, afterEq] at hcast
  exact hcast

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  obtain ⟨p, simple, few⟩ := (conjecture 6 (by decide)).1 sites sitesGeneral
  let order : Fin 6 → Fin 6 := p
  have cert := Bool.or_eq_true_iff.mp (certificateForOrder p)
  rcases cert with crossing | reflex
  · obtain ⟨i, j, ne, h⟩ := hasPairSound crossing
    apply crossesOpenSegments h
    simpa only [place, afterEq, sites, Function.comp_apply] using simple i j ne
  · obtain ⟨i, j, ne, two⟩ := hasPairSound reflex
    obtain ⟨first, second⟩ := (Bool.and_eq_true _ _).mp two
    classical
    let positions := Finset.univ.filter fun k : Fin 6 =>
      turn66 ((sites ∘ order) k) ((sites ∘ order) (next66 k))
        ((sites ∘ order) (next66 (next66 k))) * twiceArea66 (sites ∘ order) < 0
    have firstMem : i ∈ positions := Finset.mem_filter.mpr ⟨Finset.mem_univ _, realReflex first⟩
    have secondMem : j ∈ positions := Finset.mem_filter.mpr ⟨Finset.mem_univ _, realReflex second⟩
    have inclusion : ({i,j} : Finset (Fin 6)) ⊆ positions := by
      intro k member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact firstMem
      · exact secondMem
    have atLeastTwo : 2 ≤ positions.card := by
      simpa [Finset.card_pair ne] using Finset.card_le_card inclusion
    change positions.card ≤ 1 at few
    omega
