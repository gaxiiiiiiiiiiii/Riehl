import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.Data.Set.Lattice.Image
import Riehl.Ch4_Adjunctions.S4_4_Multivariable

/-!
# 4.6 局所デカルト閉圏

節の数学的な内容は同名の HTML にある。

載せない例と Remark: Set_mono のスライス圏と Ω^X の同値の記述と脚注14、例4.6.5（Set_mono は積も
終対象も持たない）、例4.6.7（集合の圏は局所デカルト閉）、注意4.6.8（∃_f, ∀_f と Σ_f, Π_f）、
例4.6.11（箙の圏）、補題4.6.15 の解釈（型理論的選択公理）と脚注15 は載せない。
-/

open CategoryTheory Functor Opposite Limits

namespace Riehl

universe v u

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  本文の定義と主張
-- ╚═════════════════════════════════════════════════════════════════════════

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 例4.6.1
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
任意の写像 f : X → Y について、X 上の述語の圏 Ω^X と Y 上の述語の圏 Ω^Y の間に、随伴の 3 つ組
∃_f ⊣ Δ_f ⊣ ∀_f がある。Y 上の述語 q について Δ_f q(x) ≔ q(f(x)) で、X 上の述語 p について、
∃_f p(y) = ⊤ であるのは f の y でのファイバーに p(x) = ⊤ を満たす x が存在するときで、
∀_f p(y) = ⊤ であるのは y でのファイバーのすべての x について p(x) = ⊤ であるときである。

X 上の述語は、Mathlib の `Set X` で書く。`Set X` は関数 `X → Prop` の型で、述語 p が x で ⊤ を取る
ことが `x ∈ p` である。Ω^X の射 p → q が存在することは `p ⊆ q` である。Ω^X は前順序なので、
随伴はガロア接続で書く。

例のうち、Ω^X がデカルト閉であることは、`Set X` の `HeytingAlgebra` のインスタンスが持つので宣言を
置かない。q ⇒ r と p ∧ q を 3 つ組で書き直す主張は、演習4.6.i に置く。
-/

section

variable {X Y : Type u}

#check Set.preimage

-- Δ_f : Ω^Y → Ω^X
def predRestrict (f : X → Y) (q : Set Y) : Set X :=
  {x | f x ∈ q}

#check Set.image

-- ∃_f : Ω^X → Ω^Y
def predExists (f : X → Y) (p : Set X) : Set Y :=
  {y | ∃ x, f x = y ∧ x ∈ p}

#check Set.kernImage

-- ∀_f : Ω^X → Ω^Y
def predForall (f : X → Y) (p : Set X) : Set Y :=
  {y | ∀ x, f x = y → x ∈ p}

-- 随伴 ∃_f ⊣ Δ_f と Δ_f ⊣ ∀_f は Mathlib の次の 2 つで済むので宣言を置かない。
#check Set.image_preimage
#check Set.preimage_kernImage

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.6.2
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏とは、圏 C であって、すべての X ∈ C についてスライス圏 C/X がデカルト閉である
ものをいう。

デカルト閉圏は 4.4 の `CartesianClosed` で、有限積を持つことを型クラスの仮定に取る。そこで、
スライス圏 C/X が有限積を持つことを型クラスの仮定に置き、構造は各 C/X のデカルト閉構造を持つ。
-/

section

variable {C : Type u} [Category.{v} C]

-- 局所デカルト閉圏
structure LocallyCartesianClosed (C : Type u) [Category.{v} C]
    [∀ X : C, HasFiniteProducts (Over X)] where
  cartesianClosed (X : C) : CartesianClosed (Over X)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.6.3
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
C が局所デカルト閉圏ならば、次が成り立つ。
(i) すべての X ∈ C について、スライス圏 C/X は局所デカルト閉である。
(ii) C が終対象を持つならば、C はデカルト閉である。

(i) の statement は、C/X のスライス (C/X)/a が有限積を持つことを型クラスの仮定に要する。これを先に
instance として置く。(ii) の statement は、C が有限積を持つことを型クラスの仮定に要する。終対象を
持つ局所デカルト閉圏が有限積を持つことは補題4.6.4(ii) に含まれるので、ここでは仮定に置く。
-/

-- (C/X)/a ≃ C/A
#check Over.iteratedSliceEquiv

-- スライス圏 C/X のスライス (C/X)/a は有限積を持つ
instance hasFiniteProducts_over_over [∀ X : C, HasFiniteProducts (Over X)] {X : C} (a : Over X) :
    HasFiniteProducts (Over a) :=
  sorry

-- (i) C/X は局所デカルト閉
noncomputable def LocallyCartesianClosed.over [∀ X : C, HasFiniteProducts (Over X)]
    (σ : LocallyCartesianClosed C) (X : C) : LocallyCartesianClosed (Over X) :=
  sorry

-- (ii) 有限積を持つ局所デカルト閉圏はデカルト閉
noncomputable def LocallyCartesianClosed.toCartesianClosed [∀ X : C, HasFiniteProducts (Over X)]
    [HasFiniteProducts C] (σ : LocallyCartesianClosed C) : CartesianClosed C :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.6.4
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
(i) 任意の局所デカルト閉圏は引き戻しを持つ。
(ii) 終対象を持つ任意の局所デカルト閉圏は、すべての有限極限を持つ。
(iii) 任意の局所デカルト閉圏のスライスは、有限極限を持つ。

本文の証明は、スライス圏が有限積を持つことだけを使う。statement の仮定はこれだけにする。
-/

-- (i) スライス圏がすべて有限積を持つ圏は引き戻しを持つ
theorem hasPullbacks_of_hasFiniteProducts_over [∀ X : C, HasFiniteProducts (Over X)] :
    HasPullbacks C :=
  sorry

-- (ii) さらに終対象を持てば、すべての有限極限を持つ
theorem hasFiniteLimits_of_hasFiniteProducts_over [∀ X : C, HasFiniteProducts (Over X)]
    [HasTerminal C] : HasFiniteLimits C :=
  sorry

-- (iii) スライス圏は有限極限を持つ
theorem hasFiniteLimits_over_of_hasFiniteProducts_over [∀ X : C, HasFiniteProducts (Over X)]
    (X : C) : HasFiniteLimits (Over X) :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 引き戻し関手と合成関手
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏 C の射 f : X → Y について、f に沿った引き戻しは関手 Δ_f : C/Y → C/X を定め、
f との合成は関手 Σ_f : C/X → C/Y を定める。Δ_f は Σ_f の右随伴である。

補題4.6.4(i) により、局所デカルト閉圏は引き戻しを持つ。ここから先は、C が引き戻しを持つことを
型クラスの仮定に置く。
-/

variable [HasPullbacks C]

#check Over.map

-- Σ_f : a ↦ fa
def compositionFunctor {X Y : C} (f : X ⟶ Y) : Over X ⥤ Over Y :=
  sorry

#check Over.pullback

-- Δ_f : b ↦ Δ_f b
noncomputable def pullbackFunctor {X Y : C} (f : X ⟶ Y) : Over Y ⥤ Over X :=
  sorry

-- 随伴 Σ_f ⊣ Δ_f は Mathlib の次の定義で済むので宣言を置かない。
#check Over.mapPullbackAdj

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.6.6
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
圏 C について、次は同値である。
(i) C は局所デカルト閉である。
(ii) C の任意の射 f : X → Y について、合成関手と引き戻し関手は、随伴の 3 つ組
    Σ_f ⊣ Δ_f ⊣ Π_f に拡張される。

(i) ⇒ (ii) は、Δ_f が右随伴を持つことで書く。関手 Π_f は、その証明の中で組み立てる。(ii) ⇒ (i) は、
射 f ごとの関手 Π_f と随伴 Δ_f ⊣ Π_f を仮定に取る。これより後の宣言も、Π_f を、Δ_f の右随伴として
仮定に取る。
-/

-- (i) ⇒ (ii): Δ_f は右随伴を持つ
theorem isLeftAdjoint_pullback [∀ X : C, HasFiniteProducts (Over X)]
    (σ : LocallyCartesianClosed C) {X Y : C} (f : X ⟶ Y) : (Over.pullback f).IsLeftAdjoint :=
  sorry

-- (ii) ⇒ (i)
noncomputable def locallyCartesianClosedOfPullbackAdjunctions
    [∀ X : C, HasFiniteProducts (Over X)]
    (P : ∀ {X Y : C} (_ : X ⟶ Y), Over X ⥤ Over Y)
    (σ : ∀ {X Y : C} (f : X ⟶ Y), Over.pullback f ⊣ P f) : LocallyCartesianClosed C :=
  sorry

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.6.9
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
任意の小圏 C と前層 X : Cᵒᵖ → Set について、X の上のスライス圏と、要素の圏 ∫X で添字づけられた
前層の圏の間に、圏の同値 Set^(Cᵒᵖ)/X ≃ Set^((∫X)ᵒᵖ) がある。

本文の証明は、関手 R : Set^(Cᵒᵖ)/X → Set^((∫X)ᵒᵖ) と L : Set^((∫X)ᵒᵖ) → Set^(Cᵒᵖ)/X を

  (Ra)(c, x) ≔ Hom(Ψ(x), a)        (LF)c ≔ ∐_{x ∈ Xc} F(c, x)

で定義し、自然同型 F ≅ RLF と LRa ≅ a を示す。Ψ(x) は、米田の補題で x ∈ Xc に対応する自然変換
Hom(−, c) ⇒ X を、スライス圏の対象と見たものである。

Mathlib の `X.Elements` は、共変関手 X : Cᵒᵖ → Set の要素の圏で、対象は (cᵒᵖ, x)、射
(cᵒᵖ, x) → (c'ᵒᵖ, x') は X(fᵒᵖ)(x) = x' を満たす C の射 f : c' → c である。これは本の ∫X の反対圏
なので、(∫X)ᵒᵖ で添字づけられた前層の圏は `X.Elements ⥤ Type v` である。

Mathlib は、∫X の代わりにコンマ圏を使った同値を持つ。
-/

section

variable {C : Type v} [SmallCategory C]

#check overEquivPresheafCostructuredArrow

-- R : a ↦ ((c, x) ↦ Hom(Ψ(x), a))
def overToElementsFunctor (X : Cᵒᵖ ⥤ Type v) : Over X ⥤ (X.Elements ⥤ Type v) :=
  sorry

-- L : F ↦ (π : (c ↦ ∐_{x ∈ Xc} F(c, x)) → X)
def elementsFunctorToOver (X : Cᵒᵖ ⥤ Type v) : (X.Elements ⥤ Type v) ⥤ Over X :=
  sorry

-- F ≅ RLF
def elementsFunctorToOverCompIso (X : Cᵒᵖ ⥤ Type v) :
    elementsFunctorToOver X ⋙ overToElementsFunctor X ≅ 𝟭 (X.Elements ⥤ Type v) :=
  sorry

-- LRa ≅ a
def overToElementsFunctorCompIso (X : Cᵒᵖ ⥤ Type v) :
    overToElementsFunctor X ⋙ elementsFunctorToOver X ≅ 𝟭 (Over X) :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 例4.6.10
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
任意の小圏 C について、圏 Set^(Cᵒᵖ) は局所デカルト閉である。

例のうち、Set^(Cᵒᵖ) がデカルト閉であることは 4.4 の `cartesianClosedFunctorToType` で、共変関手の
圏についての主張はこの宣言を Cᵒᵖ に当てはめたものなので、宣言を置かない。

statement は、Set^(Cᵒᵖ) のスライス圏が有限積を持つことを型クラスの仮定に要する。これを先に
instance として置く。
-/

-- Set^(Cᵒᵖ) のスライス圏は有限積を持つ
instance hasFiniteProducts_over_presheaf (X : Cᵒᵖ ⥤ Type v) : HasFiniteProducts (Over X) :=
  sorry

-- Set^(Cᵒᵖ) は局所デカルト閉
noncomputable def locallyCartesianClosedPresheaf : LocallyCartesianClosed (Cᵒᵖ ⥤ Type v) :=
  sorry

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.6.12
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏 C の、k : D → C, h : D → B, g : C → A, f : B → A のなす可換な四角形 fh = gk は、
標準的な自然変換 β : Σ_h Δ_k ⇒ Δ_f Σ_g と γ : Δ_g Π_f ⇒ Π_k Δ_h を定める。四角形が引き戻しで
あるとき、β と γ は可逆である。

本の対象 C は、圏 C と区別して `C₀` と書く。Π_f と Π_k は、Δ_f と Δ_k の右随伴 `Pf`・`Pk` として
仮定に取る。β は引き戻しを持つ任意の圏で定義される。

  Over.pullback k ⋙ Over.map h := Σ_h Δ_k
  Over.map g ⋙ Over.pullback f := Δ_f Σ_g
  Pf ⋙ Over.pullback g         := Δ_g Π_f
  Over.pullback h ⋙ Pk         := Π_k Δ_h
-/

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

variable {A B C₀ D : C} {f : B ⟶ A} {g : C₀ ⟶ A} {h : D ⟶ B} {k : D ⟶ C₀}

-- β : Σ_h Δ_k ⇒ Δ_f Σ_g
noncomputable def beckChevalley (w : h ≫ f = k ≫ g) :
    Over.pullback k ⋙ Over.map h ⟶ Over.map g ⋙ Over.pullback f :=
  sorry

-- γ : Δ_g Π_f ⇒ Π_k Δ_h
noncomputable def beckChevalleyConj {Pf : Over B ⥤ Over A} {Pk : Over D ⥤ Over C₀}
    (σ : Over.pullback f ⊣ Pf) (τ : Over.pullback k ⊣ Pk) (w : h ≫ f = k ≫ g) :
    Pf ⋙ Over.pullback g ⟶ Over.pullback h ⋙ Pk :=
  sorry

-- 四角形が引き戻しならば β は同型
theorem isIso_beckChevalley (p : IsPullback h k f g) : IsIso (beckChevalley p.w) :=
  sorry

-- 四角形が引き戻しならば γ は同型
theorem isIso_beckChevalleyConj {Pf : Over B ⥤ Over A} {Pk : Over D ⥤ Over C₀}
    (σ : Over.pullback f ⊣ Pf) (τ : Over.pullback k ⊣ Pk) (p : IsPullback h k f g) :
    IsIso (beckChevalleyConj σ τ p.w) :=
  sorry

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 系4.6.13
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏 C の任意の射 f : X → Y について、引き戻し関手 Δ_f : C/Y → C/X は、スライス圏の
デカルト閉構造を保存する。すなわち、C/Y の各対象 b について、自然同型
Δ_f(b ×_Y −) ≅ (Δ_f b ×_X −)Δ_f と Δ_f [b, −]_Y ≅ [Δ_f b, −]_X Δ_f がある。

  (σ.cartesianClosed Y).closure.obj (op b) := [b, −]_Y

積についての自然同型は、Δ_f が右随伴で積を保存するので、Mathlib の次の定義で済む。宣言を置かない。
-/

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [∀ X : C, HasFiniteProducts (Over X)]

#check prodComparisonNatIso

-- Δ_f [b, −]_Y ≅ [Δ_f b, −]_X Δ_f
noncomputable def pullbackClosureIso (σ : LocallyCartesianClosed C) {X Y : C} (f : X ⟶ Y)
    (b : Over Y) :
    (σ.cartesianClosed Y).closure.obj (op b) ⋙ Over.pullback f ≅
      Over.pullback f ⋙ (σ.cartesianClosed X).closure.obj (op ((Over.pullback f).obj b)) :=
  sorry

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 系4.6.14
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 局所デカルト閉圏 C の任意の射 f : X → Y について、引き戻し関手 Δ_f : C/Y → C/X は余極限を
-- 保存する。Δ_f は Π_f の左随伴なので、Mathlib の次の補題で済む。宣言を置かない。

#check Adjunction.leftAdjoint_preservesColimits

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.6.15
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏 C の射 b : B → A と a : A → X について、Π_a b : Π_a B → X の a に沿った引き戻しの
射影を e : Δ_a Π_a B → Π_a B、随伴 Δ_a ⊣ Π_a の余単位の b での成分を ε : Δ_a Π_a B → B とする。
このとき、C/B から C/X への関手の間の自然同型 Π_a Σ_b ≅ Σ_{Π_a b} Π_e Δ_ε がある。

Π は、射ごとの関手 `P` と随伴 Δ_f ⊣ Π_f の族 `σ` として仮定に取る。

  (P a).obj (Over.mk b)                       := Π_a b
  ((σ a).counit.app (Over.mk b)).left         := ε
  pullback.fst ((P a).obj (Over.mk b)).hom a  := e

主張は節末問題の演習4.6.viii の後に置く。
-/

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  節末問題
-- ╚═════════════════════════════════════════════════════════════════════════

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.i
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
X 上の述語 q の真理集合を Q ≔ {x ∈ X ∣ q(x) = ⊤}、包含を i : Q ↣ X とする。X 上の述語 p と r に
ついて、q ⇒ r = ∀_i Δ_i (r) と p ∧ q = ∃_i Δ_i (p) が成り立つ。

  (Subtype.val : q → X) := i
  {x | x ∈ q → x ∈ r}   := q ⇒ r

p ∧ q についての主張は Mathlib の次の補題で済むので、宣言を置かない。
-/

#check Subtype.image_preimage_val

-- q ⇒ r = ∀_i Δ_i (r)
theorem kernImage_preimage_val {X : Type u} (q r : Set X) :
    Set.kernImage (Subtype.val : q → X) (Subtype.val ⁻¹' r) = {x | x ∈ q → x ∈ r} :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.ii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 引き戻し関手が代入の操作と見られるという直観を調べる問題で、何を述べるかが解答に含まれるので
-- 宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.iii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
局所デカルト閉圏の合成可能な射の対 f : X → Y, g : Y → Z について、Σ_{gf} = Σ_g Σ_f,
Δ_{gf} ≅ Δ_f Δ_g, Π_{gf} ≅ Π_g Π_f が成り立つ。

Σ と Δ についての主張は Mathlib の次の 2 つで済むので、宣言を置かない。Π についての主張は、
Π_f, Π_g, Π_{gf} を Δ_f, Δ_g, Δ_{gf} の右随伴 `Pf`・`Pg`・`Pfg` として仮定に取る。
-/

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

#check Over.mapComp_eq
#check Over.pullbackComp

-- Π_{gf} ≅ Π_g Π_f
noncomputable def pushforwardCompIso {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {Pf : Over X ⥤ Over Y} {Pg : Over Y ⥤ Over Z} {Pfg : Over X ⥤ Over Z}
    (σ : Over.pullback f ⊣ Pf) (τ : Over.pullback g ⊣ Pg) (ρ : Over.pullback (f ≫ g) ⊣ Pfg) :
    Pfg ≅ Pf ⋙ Pg :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.iv
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
C の任意の同型 f : X ≅ Y について、随伴 Σ_f ⊣ Δ_f は随伴同値である。したがって、亜群は
局所デカルト閉である。

随伴が随伴同値であることは、単位と余単位が同型であることで書く。亜群についての statement は、
亜群のスライス圏が有限積を持つことを型クラスの仮定に要する。これを先に instance として置く。
-/

-- f が同型ならば Σ_f ⊣ Δ_f の単位は同型
theorem isIso_mapPullbackAdj_unit {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsIso (Over.mapPullbackAdj f).unit :=
  sorry

-- f が同型ならば Σ_f ⊣ Δ_f の余単位は同型
theorem isIso_mapPullbackAdj_counit {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsIso (Over.mapPullbackAdj f).counit :=
  sorry

end

-- 亜群のスライス圏は有限積を持つ
instance hasFiniteProducts_over_of_groupoid {G : Type u} [Groupoid.{v} G] (X : G) :
    HasFiniteProducts (Over X) :=
  sorry

-- 亜群は局所デカルト閉
noncomputable def locallyCartesianClosedOfGroupoid (G : Type u) [Groupoid.{v} G] :
    LocallyCartesianClosed G :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.v
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 合成関手 Σ_ℕ Π_t Δ_{ℕ<} : Set → Set の対象と射への作用を計算する問題で、statement を書くことが
-- 解答になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.vi
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 例4.6.11 を反射的箙の圏で考え直す問題で、例4.6.11 に宣言を置いていないので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.vii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- Cat が局所デカルト閉でないことを、関手 d¹ : 𝟚 → 𝟛 に沿った引き戻しが特定の押し出しを保存しない
-- ことで示す問題で、圏 𝟙, 𝟚, 𝟛 の間の具体的な関手と押し出しの形式化が不自然になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.6.viii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
射 f : X → Y と、X の上のスライス圏の射 u : a → b（a : A → X, b : B → X）について、Π_f u を
Π_f B の上のスライス圏の対象と見たものは、次の対象と同型である。u を B の上のスライス圏の対象と
見て、随伴 Δ_f ⊣ Π_f の余単位の b での成分 ε : Δ_f Π_f B → B に沿って引き戻し、Π_f b : Π_f B → Y の
f に沿った引き戻しの射影 g : Δ_f Π_f B → Π_f B に沿って pushforward を取ったものである。

Π は、射ごとの関手 `P` と随伴 Δ_f ⊣ Π_f の族 `σ` として仮定に取る。

  Over.mk ((P f).map u).left          := Π_f u
  ((σ f).counit.app b).left           := ε
  pullback.fst ((P f).obj b).hom f    := g
-/

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (P : ∀ {X Y : C} (_ : X ⟶ Y), Over X ⥤ Over Y)
  (σ : ∀ {X Y : C} (f : X ⟶ Y), Over.pullback f ⊣ P f)

-- Π_f u ≅ Π_g Δ_ε u
noncomputable def pushforwardMapIso {X Y : C} (f : X ⟶ Y) {a b : Over X} (u : a ⟶ b) :
    Over.mk ((P f).map u).left ≅
      (P (pullback.fst ((P f).obj b).hom f)).obj
        ((Over.pullback ((σ f).counit.app b).left).obj (Over.mk u.left)) :=
  sorry

-- 補題4.6.15: Π_a Σ_b ≅ Σ_{Π_a b} Π_e Δ_ε
noncomputable def pushforwardCompositionIso {A B X : C} (b : B ⟶ A) (a : A ⟶ X) :
    Over.map b ⋙ P a ≅
      Over.pullback ((σ a).counit.app (Over.mk b)).left ⋙
        P (pullback.fst ((P a).obj (Over.mk b)).hom a) ⋙
          Over.map ((P a).obj (Over.mk b)).hom :=
  sorry

end

end Riehl
