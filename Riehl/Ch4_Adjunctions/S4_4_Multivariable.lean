import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Parametrized
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Category.Pointed

/-!
# 4.4 反変随伴関手と多変数随伴関手

節の数学的な内容は同名の HTML にある。

載せない例と Remark: 節冒頭の引用、節の導入の双対性（Mathlib の `Adjunction.op`・`Adjunction.unop`）、
反単調ガロア接続の記述、例4.4.2（零点集合と消える多項式。
`MvPolynomial.zeroLocus_vanishingIdeal_galoisConnection`）、例4.4.3（構文と意味論の間のガロア接続）、
例4.4.8（両側加群のテンソル積）、例4.4.9（集合の積と写像の集合。`Types.tensorProductAdjunction`）、
Fin と Cat がデカルト閉であることの記述、例4.4.14（空間の便利な圏）、例4.4.15（テンソル積と hom）、
例4.4.18（ループ空間と懸垂）、閉モノイダル圏と n 変数随伴の記述、脚注10〜12 は載せない。
-/

open CategoryTheory Functor Opposite Limits

namespace Riehl

universe v u₁ u₂ u₃

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  本文の定義と主張
-- ╚═════════════════════════════════════════════════════════════════════════

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.4.1
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
一対の反変関手 F : Cᵒᵖ → D と G : Dᵒᵖ → C は、c ∈ C と d ∈ D について自然な同型
Hom(Fc, d) ≅ Hom(Gd, c) が存在するとき互いに左随伴であるといい、c ∈ C と d ∈ D について自然な同型
Hom(d, Fc) ≅ Hom(c, Gd) が存在するとき互いに右随伴であるという。

ここでは本の定義でなく、Mathlib の随伴で定義する。互いに左随伴は随伴 `F ⊣ G.rightOp`、互いに
右随伴は随伴 `F.rightOp ⊣ G` である。本の定義の自然同型は、この定義から得る主張として置く。
-/

#check Functor.rightOp
section

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

-- 互いに左随伴
-- Hom(Fcᵒᵖ, d) ≅ Hom(cᵒᵖ, Gᵒᵖd)
def MutualLeftAdjoint (F : Cᵒᵖ ⥤ D) (G : Dᵒᵖ ⥤ C) : Type _ :=
  F ⊣ G.rightOp

-- 互いに右随伴
-- Hom(Fᵒᵖd, c) ≅ Hom(d, Gdᵒᵖ)
def MutualRightAdjoint (F : Cᵒᵖ ⥤ D) (G : Dᵒᵖ ⥤ C) : Type _ :=
  F.rightOp ⊣ G

variable {F : Cᵒᵖ ⥤ D} {G : Dᵒᵖ ⥤ C}

#check Coyoneda.objOpOp

-- 互いに左随伴な対の自然同型 Hom(Fc, d) ≅ Hom(Gd, c)
def homIsoOfMutualLeftAdjoint (σ : MutualLeftAdjoint F G) :
    F.rightOp ⋙ coyoneda ≅ (G.rightOp ⋙ coyoneda).flip := by
  let σ' := σ.compCoyonedaIso
  have HF : opOp C ⋙ F.op = F.rightOp  := rfl
  have HG :(G.rightOp ⋙ coyoneda).flip = coyoneda.flip ⋙ (whiskeringLeft _ _ _).obj G.rightOp := rfl
  rw [<- HF, CategoryTheory.Functor.assoc, HG]
  clear HF HG
  apply ((opOp C).isoWhiskerLeft σ').trans
  refine (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ?_ _
  -- show : Hom_{Cᵒᵖ}(c, -) ≅ Hom_C(-, c)
  exact NatIso.ofComponents fun c => Coyoneda.objOpOp c




-- 互いに右随伴な対の自然同型 Hom(d, Fc) ≅ Hom(c, Gd)
def homIsoOfMutualRightAdjoint (σ : MutualRightAdjoint F G) :
    F ⋙ yoneda ≅ (G ⋙ yoneda).flip := by
  change F ⋙ yoneda ≅ coyoneda ⋙ (whiskeringLeft _ _ _).obj G
  -- Hom_{Dᵒᵖ}(d, -) ≅ Hom_D(-, d)
  let e : opOp D ⋙ coyoneda ≅ yoneda := NatIso.ofComponents fun d => Coyoneda.objOpOp d
  exact F.isoWhiskerLeft e.symm ≪≫ σ.compCoyonedaIso

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.4.4
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
関手 F : A → B について、各 b ∈ B に対して関手 Hom(F-, b) : Aᵒᵖ → Set の表現、すなわち対象
Gb ∈ A と a について自然な同型 (4.4.5) Hom(Fa, b) ≅ Hom(a, Gb) が与えられたとき、b を Gb に送る
関手 G : B → A と、(4.4.5) を同型とする随伴 F ⊣ G が得られる。b を Gb に送り、(4.4.5) を同型と
する F の右随伴は、射の行き先も G と等しい。
-/

section



variable {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{v} B]

variable {F : A ⥤ B} {G : B → A}

#check Adjunction.rightAdjointOfEquiv

-- Hom(F-, b) の表現 Gb を b ごとに指定して得られる関手 G : B → A
def rightAdjointOfRepresentableBy (σ : ∀ b, (F.op ⋙ yoneda.obj b).RepresentableBy (G b)) :
    B ⥤ A where
  obj := G
  map {b b'} f := (σ b').homEquiv.symm ((σ b).homEquiv (𝟙 (G b)) ≫ f)
  map_id b := by simp
  map_comp {a b c} f g := by
    apply (σ c).homEquiv.injective
    have E := (σ b).homEquiv_eq ((σ b).homEquiv.symm ((σ a).homEquiv (𝟙 (G a)) ≫ f))
    simp only [comp_obj, op_obj, yoneda_obj_obj, Equiv.apply_symm_apply, Functor.comp_map, op_map,
      Quiver.Hom.unop_op, yoneda_obj_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at E
    simp [(σ c).homEquiv_comp, reassoc_of% E]






#check Adjunction.adjunctionOfEquivRight
#check Adjunction.mkOfHomEquiv

-- (4.4.5) を同型とする随伴 F ⊣ G
def adjunctionOfRepresentableBy
    -- ∀ b, (Hom(-, G b) ≅ Hom(F-, d))
    (σ : ∀ b, (F.op ⋙ yoneda.obj b).RepresentableBy (G b)) :
    F ⊣ rightAdjointOfRepresentableBy σ :=
  Adjunction.mkOfHomEquiv {
    homEquiv a b := (σ b).homEquiv.symm
    homEquiv_naturality_left_symm {a a'} b f g := by
      erw [(σ b).homEquiv_comp f g]; rfl
    homEquiv_naturality_right {a b b'} f g := by
      simp only [rightAdjointOfRepresentableBy, comp_obj, op_obj, yoneda_obj_obj]
      erw [(σ b').comp_homEquiv_symm]; congr 1
      simp only [Functor.comp_map, op_obj, op_map, Quiver.Hom.unop_op, yoneda_obj_map, comp_obj,
        yoneda_obj_obj, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      rw [<- Category.assoc]; congr 1
      have := (σ b).homEquiv_comp ((σ b).homEquiv.symm f) (𝟙 (G b))
      dsimp only [comp_obj, op_obj, yoneda_obj_obj, Functor.comp_map, op_map, Quiver.Hom.unop_op,
        yoneda_obj_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at this
      erw [<- this]
      simp
  }

#check Adjunction.representableBy
#print Functor.RepresentableBy


-- Hom(F-, b) の表現から得られる F の右随伴の一意性
theorem rightAdjointOfRepresentableBy_representableBy {G' : B ⥤ A} (τ : F ⊣ G') :
    rightAdjointOfRepresentableBy τ.representableBy = G' := by
  apply CategoryTheory.Functor.ext ?_ ?_
  · intro b; simp [rightAdjointOfRepresentableBy]
  · intro b b' f
    simp only [rightAdjointOfRepresentableBy, comp_obj, op_obj, yoneda_obj_obj,
      Adjunction.representableBy_homEquiv, Equiv.symm_symm, eqToHom_naturality, eqToHom_refl,
      Category.id_comp]
    rw [τ.homEquiv_apply, τ.homEquiv_symm_apply]
    rw [F.map_id, Category.id_comp, G'.map_comp, τ.right_triangle_components_assoc]
    erw [eqToHom_refl]; simp


/-
双対の主張は、関手 G : B → A について、各 a ∈ A に対して対象 Fa ∈ B と、b ∈ B について自然な同型
Hom(Fa, b) ≅ Hom(a, Gb) が与えられたとき、対応 F : ob A → ob B が G の左随伴に一意に拡張される
ことである。Mathlib の次の 2 つで済むので宣言を置かない。
-/

#check Adjunction.leftAdjointOfEquiv
#check Adjunction.adjunctionOfEquivLeft

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.4.6
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
双関手 F : A × B → C について、次が成り立つ。
(i) 各 a ∈ A について関手 F(a, −) : B → C が右随伴 G_a : C → B を持つならば、G(a, −) ≔ G_a を
    満たし、同型 Hom(F(a, b), c) ≅ Hom(b, G(a, c)) が 3 つの変数すべてについて自然であるような
    双関手 G : Aᵒᵖ × C → B が、ただ 1 つ存在する。
(ii) 各 b ∈ B について関手 F(−, b) : A → C が右随伴 H_b : C → A を持つならば、H(b, −) ≔ H_b を
    満たし、同型 Hom(F(a, b), c) ≅ Hom(a, H(b, c)) が 3 つの変数すべてについて自然であるような
    双関手 H : Bᵒᵖ × C → A が、ただ 1 つ存在する。
(iii) (i) と (ii) の仮定がどちらも成り立つとき、各 c ∈ C について、関手 G(−, c) : Aᵒᵖ → B と
    H(−, c) : Bᵒᵖ → A は互いに右随伴である。

双関手は、積圏からの関手 A × B → C でなく、関手圏への関手 A → C^B で書く。

(i) の「G(a, −) ≔ G_a を満たし、同型が 3 つの変数すべてについて自然」は、Mathlib の `F ⊣₂ G` に
あたる。(ii) は、(i) を F の 2 つの変数を入れ替えた双関手に当てはめたものなので、宣言を置かない。
-/

section

variable {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{v} B]
  {C : Type u₃} [Category.{v} C]

variable {F : A ⥤ B ⥤ C} {G : A → C ⥤ B}

#print ParametrizedAdjunction

-- a ごとの随伴 F(a, −) ⊣ G(a, −) の族で、同型 Hom(F(a, b), c) ≅ Hom(b, G(a, c)) が a についても自然なもの
structure MyParametrizedAdjunction (F : A ⥤ B ⥤ C) (G : Aᵒᵖ ⥤ C ⥤ B) where
  adj (a : A) : F.obj a ⊣ G.obj (op a)
  unit_whiskerRight_map {a a' : A} (f : a ⟶ a') :
    (adj a).unit ≫ whiskerRight (F.map f) _ = (adj a').unit ≫ whiskerLeft _ (G.map f.op)

-- G(a, −) ≔ G_a を満たす双関手 G : Aᵒᵖ × C → B
def rightAdjoint₂ (σ : ∀ a, F.obj a ⊣ G a) : Aᵒᵖ ⥤ C ⥤ B where
  obj a := G (unop a)
  map {a a'} f := {
    app c := by
      apply ((σ a'.unop).homEquiv ((G a.unop).obj c) c).toFun
      apply  (F.map f.unop).app ((G a.unop).obj c) ≫ _
      apply ((σ a.unop).homEquiv  ((G (unop a)).obj c) c).invFun
      exact 𝟙 _
    naturality {c c'} g := by
      simp only [Equiv.invFun_as_coe, Equiv.toFun_as_coe]
      erw [(σ a'.unop).homEquiv_apply, (σ a'.unop).homEquiv_apply]
      erw [(σ a.unop).homEquiv_symm_apply, (σ a.unop).homEquiv_symm_apply]
      simp only [comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, map_comp,
        Category.assoc]
      rw [<- (σ a'.unop).unit_naturality_assoc]
      rw [<- (G a'.unop).map_comp, <- (G a'.unop).map_comp]
      rw [(F.map f.unop).naturality_assoc, (σ a.unop).counit_naturality]
      simp
  }
  map_id a := by ext c; simp
  map_comp {x y z} f g := by
    ext c; simp only [unop_comp, map_comp, NatTrans.comp_app, Equiv.invFun_as_coe, Category.assoc,
      Equiv.toFun_as_coe]
    erw [(σ z.unop).homEquiv_apply, (σ z.unop).homEquiv_apply, (σ y.unop).homEquiv_apply]
    erw [(σ x.unop).homEquiv_symm_apply, (σ y.unop).homEquiv_symm_apply]
    simp only [comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, map_comp, Category.assoc]
    rw [<- (σ (unop z)).unit_naturality_assoc]
    rw [<- (σ (unop z)).unit_naturality_assoc]
    rw [<- (σ (unop z)).unit_naturality_assoc]
    slice_rhs 4 6 => rw [<- (G (unop z)).map_comp, <- (G (unop z)).map_comp]
    rw [(F.map g.unop).naturality_assoc, (σ (unop y)).counit_naturality]
    simp only [map_comp]
    slice_rhs 2 5 =>
      rw [<- map_comp, <- map_comp, <- map_comp]
      rw [(F.map g.unop).naturality_assoc]
      rw [(σ (unop y)).counit_naturality]
      rw [(F.map g.unop).naturality_assoc]
      rw [(σ (unop y)).left_triangle_components_assoc]
    simp



-- 各 a での随伴を F(a, −) ⊣ G_a とする F ⊣₂ G
def parametrizedAdjunctionOfAdjunctions (σ : ∀ a, F.obj a ⊣ G a) :
    F ⊣₂ rightAdjoint₂ σ :=
  ParametrizedAdjunction.mk' σ (by
    intro a a' f b c g
    simp only [rightAdjoint₂, Equiv.invFun_as_coe, Equiv.toFun_as_coe, Quiver.Hom.unop_op]
    erw [(σ a).homEquiv_apply, (σ a).homEquiv_apply]
    erw [(σ a').homEquiv_apply, (σ a').homEquiv_symm_apply]
    simp only [comp_obj, map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    rw [<- (σ a).unit_naturality_assoc, <- (σ a).unit_naturality_assoc]
    slice_rhs 3 4 => rw [<- map_comp, (F.map f).naturality]
    slice_rhs 3 4 => rw  [<- map_comp, Category.assoc, (σ a').counit_naturality]
    rw [<- map_comp, <- map_comp]
    congr 1; congr 1
    rw [<- Category.assoc, <- Category.assoc]
    congr 1
    rw [(F.map f).naturality, Category.assoc, (σ a').left_triangle_components]
    simp)

-- 各 a の右随伴から得られる双関手の一意性
theorem rightAdjoint₂_adj {G' : Aᵒᵖ ⥤ C ⥤ B} (τ : F ⊣₂ G') :
    rightAdjoint₂ τ.adj = G' := by
  apply CategoryTheory.Functor.ext (by simp [rightAdjoint₂]) ?_
  intro a a' f; ext c
  simp only [rightAdjoint₂, op_unop, Equiv.invFun_as_coe, Equiv.toFun_as_coe, eqToHom_refl,
    eqToHom_naturality, Category.id_comp]
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_symm_apply]
  simp only [comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, map_comp]
  have E := τ.unit_whiskerRight_map f.unop
  have Ea := congr_app E ((G'.obj a).obj c)
  simp only [id_obj, op_unop, comp_obj, NatTrans.comp_app, whiskerRight_app, Quiver.Hom.op_unop,
    whiskerLeft_app] at Ea
  rw [<- Category.assoc, Ea, Category.assoc]; clear Ea
  rw [<- (G'.map f).naturality, (τ.adj (unop a)).right_triangle_components_assoc]


-- G(−, c) と H(−, c) は互いに右随伴
def mutualRightAdjointFlipObj
    {G : Aᵒᵖ ⥤ C ⥤ B} {H : Bᵒᵖ ⥤ C ⥤ A}
    (σ : F ⊣₂ G) (τ : F.flip ⊣₂ H) (c : C) :
    MutualRightAdjoint (G.flip.obj c) (H.flip.obj c) := by
  apply Adjunction.mkOfHomEquiv
  refine {
    homEquiv a b :=
       (opEquiv _ _).trans (((σ.adj a).homEquiv b.unop c).symm.trans ((τ.adj b.unop).homEquiv a c))
    homEquiv_naturality_right {a b b'} f g := by
      simp only [rightOp_obj, flip_obj_obj, opEquiv, op_unop, Equiv.trans_apply, Equiv.coe_fn_mk,
        unop_comp, flip_obj_map] at ⊢ f
      erw [σ.homEquiv_symm_naturality_two g.unop f.unop]
      erw [<- τ.homEquiv_naturality_one]
      rfl
    homEquiv_naturality_left_symm {a a' b} f g := by
      simp only [flip_obj_obj, rightOp_obj, opEquiv, op_unop, Equiv.symm_trans, Equiv.symm_symm,
        Equiv.symm_mk, Equiv.trans_apply, Equiv.coe_fn_mk, rightOp_map, flip_obj_map] at g ⊢
      erw [τ.homEquiv_symm_naturality_two f g]
      simp only [flip_obj_obj, flip_obj_map, op_unop]
      erw [σ.homEquiv_naturality_one]
      rfl
  }




-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.4.7
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
2 変数随伴とは、3 つの双関手 F : A × B → C, G : Aᵒᵖ × C → B, H : Bᵒᵖ × C → A に、a ∈ A, b ∈ B,
c ∈ C について自然な同型 Hom(F(a, b), c) ≅ Hom(b, G(a, c)) ≅ Hom(a, H(b, c)) を添えたものである。
F がモノイダル積であるとき、G を F の左閉包、H を F の右閉包という。両方の閉包が存在する F を
双閉といい、F : C × C → C が双閉で 2 つの引数について自然に対称であるとき、F は閉であるという。

2 変数随伴は `F ⊣₂ G` と `F.flip ⊣₂ H` の組で書く。
-/

-- 2 変数随伴
structure TwoVariableAdjunction (F : A ⥤ B ⥤ C) (G : Aᵒᵖ ⥤ C ⥤ B) (H : Bᵒᵖ ⥤ C ⥤ A) where
  -- Hom(F(a, b), c) ≅ Hom(b, G(a, c))
  adj₁ : F ⊣₂ G
  -- Hom(F(a, b), c) ≅ Hom(a, H(b, c))
  adj₂ : F.flip ⊣₂ H

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.4.10
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
デカルト閉圏とは、有限積を持つ圏 C であって、積の双関手 − × − : C × C → C が閉であるものをいう。

積の双関手が閉であることは、積の双関手が 2 つの引数について自然に対称なので、2 変数随伴の F で
あることである。ここでは、双関手 G : Cᵒᵖ × C → C と、a, b, c ∈ C について自然な同型
Hom(a × b, c) ≅ Hom(b, G(a, c)) を持つことを定義にし、積の双関手が 2 変数随伴の F であることは、
この定義から得る主張として置く。もう一方の同型 Hom(a × b, c) ≅ Hom(a, H(b, c)) は、H を G と
同じ双関手に取って得られる。

Mathlib は、デカルト閉圏を、積をテンソル積とするモノイダル圏 `CartesianMonoidalCategory C` が
`MonoidalClosed C` であることとして書く。
-/

#check prod.functor

-- デカルト閉圏
structure CartesianClosed (C : Type u₁) [Category.{v} C] [HasFiniteProducts C] where
  closure : Cᵒᵖ ⥤ C ⥤ C
  -- Hom(a × b, c) ≅ Hom(b, closure(a, c))
  adj : prod.functor ⊣₂ closure

-- 積の因子の入れ替え a × − ≅ − × a
@[simps!]
noncomputable def prodFunctorObjIsoFlipObj {C : Type u₁} [Category.{v} C] [HasFiniteProducts C]
    (a : C) : prod.functor.obj a ≅ prod.functor.flip.obj a := by
  apply NatIso.ofComponents (fun b => Limits.prod.braiding a b) ?_
  intro b b' f
  simp only [flip_obj_obj, prod.functor_obj_map, prod.braiding_hom, flip_obj_map,
    prod.functor_map_app]
  erw [prod.lift_map, Category.comp_id]
  apply prod.hom_ext
  · erw [prod.lift_fst, Category.assoc, prod.lift_fst, prod.map_snd]; rfl
  · erw [Category.assoc, prod.lift_snd, prod.lift_snd, prod.map_fst, Category.comp_id]

-- Hom(a × b, c) ≅ Hom(a, closure(b, c))
noncomputable def CartesianClosed.flipAdj {C : Type u₁} [Category.{v} C] [HasFiniteProducts C]
    (σ : CartesianClosed C) : prod.functor.flip ⊣₂ σ.closure where
  adj a := (σ.adj.adj a).ofNatIsoLeft (prodFunctorObjIsoFlipObj a)
  unit_whiskerRight_map {a a'} f := by
    simp only [Adjunction.ofNatIsoLeft_unit, Category.assoc]
    ext b;
    simp only [id_obj, comp_obj, flip_obj_obj, NatTrans.comp_app, whiskerRight_app, flip_map_app,
      prod.functor_obj_map, whiskerLeft_app, NatTrans.naturality]
    rw [prodFunctorObjIsoFlipObj_hom_app, prodFunctorObjIsoFlipObj_hom_app]
    simp only [prod.functor]
    have E := congr_app (σ.adj.unit_whiskerRight_map f) b
    simp only [id_obj, prod.functor, comp_obj, NatTrans.comp_app, whiskerRight_app,
      whiskerLeft_app] at E
    slice_rhs 1 3 =>
      rw [<- Category.assoc, <- E, Category.assoc, <- map_comp]
      rw [prod.comp_lift, prod.map_fst, prod.map_snd, Category.comp_id]
    slice_lhs 1 3 =>
      rw [<- map_comp, prod.lift_map, Category.comp_id]

-- 同型 Hom(a × b, c) ≅ Hom(a, closure(b, c)) からデカルト閉圏の構造を得る
noncomputable def CartesianClosed.ofFlipAdj {C : Type u₁} [Category.{v} C] [HasFiniteProducts C]
    (closure : Cᵒᵖ ⥤ C ⥤ C) (adj : prod.functor.flip ⊣₂ closure) : CartesianClosed C where
  closure := closure
  adj := {
    adj c := (adj.adj c).ofNatIsoLeft (prodFunctorObjIsoFlipObj c).symm
    unit_whiskerRight_map {x y} f := by
      simp only [Adjunction.ofNatIsoLeft_unit, Iso.symm_hom, Category.assoc]
      rw [<- Functor.whiskerRight_comp]
      have E : ((prodFunctorObjIsoFlipObj x).inv ≫ prod.functor.map f) = prod.functor.flip.map f ≫ (prodFunctorObjIsoFlipObj y).inv := by {
        ext c; simp only [flip_obj_obj, NatTrans.comp_app, prodFunctorObjIsoFlipObj_inv_app,
          prod.functor_map_app, flip_map_app, prod.functor_obj_map]
        apply prod.hom_ext
        · erw [Category.assoc, prod.map_fst, <- Category.assoc, prod.lift_fst]
          erw [Category.assoc, prod.lift_fst, prod.map_snd]; rfl
        · erw [Category.assoc, prod.map_snd, <- Category.assoc, prod.lift_snd]
          erw [Category.assoc, prod.lift_snd, prod.map_fst]; rfl
      }
      rw [E, Functor.whiskerRight_comp]
      erw [<- Category.assoc, adj.unit_whiskerRight_map f]
      rw [Category.assoc, Functor.whiskerLeft_comp_whiskerRight]
  }




-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.4.11
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
任意の小圏 C について、関手圏 Set^C はデカルト閉である。

本文の証明は、関手 F, G : C → Set に対して関手 G^F : C → Set を

  G^F(c) ≔ {Hom(c, −) × F ⇒ G}        (4.4.13)

で定義し、自然変換 ev : G^F × F ⇒ G を定義して、β : H ⇒ G^F を (β × F) ≫ ev : H × F ⇒ G に
送る写像が H について自然な全単射

  {H × F ⇒ G} ≅ {H ⇒ G^F}        (4.4.12)

であることを示す。
-/

section

variable {C : Type v} [SmallCategory C]

-- G^F
#check Functor.functorHom

#check Functor.whiskeringLeft

-- G^F : c ↦ {Hom(c, −) × F ⇒ G}
noncomputable def functorExp (F G : C ⥤ Type v) : C ⥤ Type v :=
  coyoneda.rightOp ⋙ (prod.functor.flip.obj F).op ⋙ yoneda.obj G

-- 関手の積 H × F : c ↦ Hc × Fc
#check FunctorToTypes.prod

-- ev : G^F × F ⇒ G
noncomputable def functorExpEv (F G : C ⥤ Type v) :
    FunctorToTypes.prod (functorExp F G) F ⟶ G where
  app c := TypeCat.ofHom <| fun p =>
    p.1.app c ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app c ⟨𝟙 c, p.2⟩)
  naturality {c c'} f := by
    ext ⟨(σ : coyoneda.obj (op c) ⨯ F ⟶ G), Fc⟩
    have E : (FunctorToTypes.binaryProductIso (coyoneda.obj (op c')) F).inv ≫
          prod.map (coyoneda.map f.op) (𝟙 F) =
        FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyoneda.map f.op)
            FunctorToTypes.prod.snd ≫
          (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv := by
      apply prod.hom_ext <;>
        simp [reassoc_of% FunctorToTypes.binaryProductIso_inv_comp_fst]
    change σ.app c' (((FunctorToTypes.binaryProductIso (coyoneda.obj (op c')) F).inv ≫
        prod.map (coyoneda.map f.op) (𝟙 F)).app c' ⟨𝟙 c', F.map f Fc⟩) =
      G.map f (σ.app c
        ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app c ⟨𝟙 c, Fc⟩))
    have N : (coyoneda.obj (op c) ⨯ F).map f
          ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app c ⟨𝟙 c, Fc⟩) =
        (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app c'
          ⟨𝟙 c ≫ f, F.map f Fc⟩ :=
      (NatTrans.naturality_apply _ f _).symm
    rw [E, ← NatTrans.naturality_apply, N, Category.id_comp]
    change σ.app c' ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app c'
      ⟨f ≫ 𝟙 c', F.map f Fc⟩) = _
    rw [Category.comp_id]

-- {G ⇒ H^F} ≅ {F × G ⇒ H}
#check FunctorToTypes.functorHomEquiv

-- 極限としての積 H ⨯ F と `FunctorToTypes.prod H F` の同型
#check FunctorToTypes.binaryProductIso

#check coyonedaEquiv_comp

-- 元 Hc に対応する自然変換 Hom(c, −) ⇒ H に σ を合成したものは、元 σ_c(Hc) に対応する自然変換
theorem coyonedaEquiv_symm_comp {H K : C ⥤ Type v} {c : C} (Hc : H.obj c) (σ : H ⟶ K) :
    coyonedaEquiv.symm Hc ≫ σ = coyonedaEquiv.symm (σ.app c Hc) := by
  symm
  rw [Equiv.symm_apply_eq, coyonedaEquiv_comp]; simp


-- (4.4.12): H について自然な同型 {H × F ⇒ G} ≅ {H ⇒ G^F}
noncomputable def functorExpIso (F G : C ⥤ Type v) :
    (prod.functor.flip.obj F).op ⋙ yoneda.obj G ≅ yoneda.obj (functorExp F G) := by
  apply NatIso.ofComponents ?_ ?_
  · intro H
    refine {
      hom := TypeCat.ofHom fun (σ : unop H ⨯ F ⟶ G) => {
        app c := TypeCat.ofHom fun Hc => prod.map (coyonedaEquiv.symm Hc) (𝟙 F) ≫ σ
        naturality {c c'} f := by
          ext Hc
          change prod.map (coyonedaEquiv.symm ((unop H).map f Hc)) (𝟙 F) ≫ σ =
            prod.map (coyoneda.map f.op) (𝟙 F) ≫ prod.map (coyonedaEquiv.symm Hc) (𝟙 F) ≫ σ
          rw [coyonedaEquiv_symm_map, prod.map_comp_id, Category.assoc] }
      inv := TypeCat.ofHom fun (σ : unop H ⟶ functorExp F G) =>
        (FunctorToTypes.binaryProductIso (unop H) F).hom ≫
          FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ σ) FunctorToTypes.prod.snd ≫
            functorExpEv F G
      hom_inv_id := by
        ext (σ : unop H ⨯ F ⟶ G)
        apply NatTrans.ext; ext c (p : (unop H ⨯ F).obj c)
        set P := (FunctorToTypes.binaryProductIso (unop H) F).hom.app c p
        have E : (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv ≫
              prod.map (coyonedaEquiv.symm P.1) (𝟙 F) =
            FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyonedaEquiv.symm P.1)
                FunctorToTypes.prod.snd ≫
              (FunctorToTypes.binaryProductIso (unop H) F).inv := by
          apply prod.hom_ext <;>
            simp [reassoc_of% FunctorToTypes.binaryProductIso_inv_comp_fst]
        change σ.app c (((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv ≫
          prod.map (coyonedaEquiv.symm P.1) (𝟙 F)).app c ⟨𝟙 c, P.2⟩) = σ.app c p
        rw [E]
        change σ.app c ((FunctorToTypes.binaryProductIso (unop H) F).inv.app c
          ⟨(coyonedaEquiv.symm P.1).app c (𝟙 c), P.2⟩) = σ.app c p
        rw [coyonedaEquiv_symm_app_apply, Functor.map_id_apply]
        change σ.app c ((FunctorToTypes.binaryProductIso (unop H) F).inv.app c P) = σ.app c p
        simp [P]
      inv_hom_id := by
        ext (σ : unop H ⟶ functorExp F G)
        apply NatTrans.ext; ext c Hc
        set β : coyoneda.obj (op c) ⨯ F ⟶ G := σ.app c Hc
        change prod.map (coyonedaEquiv.symm Hc) (𝟙 F) ≫
          (FunctorToTypes.binaryProductIso (unop H) F).hom ≫
            FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ σ) FunctorToTypes.prod.snd ≫
              functorExpEv F G = β
        have E₁ : prod.map (coyonedaEquiv.symm Hc) (𝟙 F) ≫
              (FunctorToTypes.binaryProductIso (unop H) F).hom =
            (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).hom ≫
              FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyonedaEquiv.symm Hc)
                FunctorToTypes.prod.snd := by
          rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
          apply prod.hom_ext <;>
            simp [reassoc_of% FunctorToTypes.binaryProductIso_inv_comp_fst]
        have E₂ : (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyonedaEquiv.symm Hc)
                FunctorToTypes.prod.snd :
                FunctorToTypes.prod (coyoneda.obj (op c)) F ⟶ FunctorToTypes.prod (unop H) F) ≫
              FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ σ) FunctorToTypes.prod.snd =
            FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyonedaEquiv.symm Hc ≫ σ)
              FunctorToTypes.prod.snd :=
          rfl
        rw [reassoc_of% E₁, reassoc_of% E₂, coyonedaEquiv_symm_comp]
        apply NatTrans.ext; ext x p
        set P := (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).hom.app x p
        have E₄ : (FunctorToTypes.binaryProductIso (coyoneda.obj (op x)) F).inv ≫
              prod.map (coyoneda.map P.1.op) (𝟙 F) =
            FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ coyoneda.map P.1.op)
                FunctorToTypes.prod.snd ≫
              (FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv := by
          apply prod.hom_ext <;>
            simp [reassoc_of% FunctorToTypes.binaryProductIso_inv_comp_fst]
        change β.app x (((FunctorToTypes.binaryProductIso (coyoneda.obj (op x)) F).inv ≫
          prod.map (coyoneda.map P.1.op) (𝟙 F)).app x ⟨𝟙 x, P.2⟩) = β.app x p
        rw [E₄]
        change β.app x ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app x
          ⟨P.1 ≫ 𝟙 x, P.2⟩) = β.app x p
        rw [Category.comp_id]
        change β.app x ((FunctorToTypes.binaryProductIso (coyoneda.obj (op c)) F).inv.app x P) =
          β.app x p
        simp [P]
    }
  · intro H K σ
    ext τ
    simp only [yoneda_obj_obj, comp_obj, op_obj, flip_obj_obj, Functor.comp_map, op_map,
      flip_obj_map, prod.functor_map_app, yoneda_obj_map, TypeCat.Fun.toFun_apply, comp_apply,
      ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    ext c Ck
    simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, comp_apply]
    erw [TypeCat.Fun.mk_apply, TypeCat.Fun.mk_apply, TypeCat.Fun.mk_apply]
    erw [<- Category.assoc]
    congr; simp only [EquivLike.coe_apply]
    erw [Quiver.Hom.unop_op, prod.map_map, Category.comp_id]
    congr
    symm
    rw [Equiv.symm_apply_eq, coyonedaEquiv_comp]
    simp

#check FunctorToTypes.monoidalClosed

-- Set^C はデカルト閉
noncomputable def cartesianClosedFunctorToType : CartesianClosed (C ⥤ Type v) := by
  apply CartesianClosed.ofFlipAdj ?closure ?adj
  case closure := {
    obj F := {
      obj G := functorExp F.unop G
      map {G G'} σ := (coyoneda.rightOp ⋙ (prod.functor.flip.obj (unop F)).op).whiskerLeft (yoneda.map σ)
    }
    map {F F'} σ := {
      app G := Functor.whiskerRight ((coyoneda (C := C)).rightOp.whiskerLeft (NatTrans.op (prod.functor.flip.map σ.unop)))  (yoneda.obj G)
      naturality {G G'} τ := by
        ext c ε; erw [NatTrans.comp_app]
    }
  }
  case adj := {
    adj F := by
      -- simp only
      apply Adjunction.mkOfHomEquiv
      refine {
        homEquiv G G' := ((functorExpIso F G').app (op G)).toEquiv
        homEquiv_naturality_left_symm {G G' H} σ (τ : G' ⟶ functorExp F H) :=
          congr_arg (fun e => e.hom τ) ((functorExpIso F H).inv.naturality σ.op)
        homEquiv_naturality_right {G H H'} σ τ := by
          ext c Gc
          simp only [flip_obj_obj, comp_obj, op_obj, yoneda_obj_obj, functorExpIso, rightOp_obj,
            NatIso.ofComponents.app, Iso.toEquiv_apply, ConcreteCategory.hom_ofHom,
            TypeCat.Fun.toFun_apply]
          conv =>
             arg 1; arg 1; arg 1; erw [TypeCat.Fun.mk_apply]; simp only

          conv =>
            arg 2; arg 1; arg 1; erw [TypeCat.Fun.mk_apply, NatTrans.comp_app];
            simp only [whiskerLeft_app,comp_obj, rightOp_obj, op_obj, flip_obj_obj, yoneda_map_app]
          erw [comp_apply]
          simp only [ConcreteCategory.hom_ofHom]
          erw [TypeCat.Fun.mk_apply, TypeCat.Fun.mk_apply]
      }
    unit_whiskerRight_map {F F'} σ := by
      ext G c (Gc : G.obj c)
      simp only [comp_obj, flip_obj_obj, id_obj, op_obj, yoneda_obj_obj, functorExpIso, rightOp_obj,
        NatIso.ofComponents.app, NatTrans.comp_app, Adjunction.mkOfHomEquiv_unit_app,
        Iso.toEquiv_apply, ConcreteCategory.hom_ofHom, whiskerRight_app, flip_map_app,
        prod.functor_obj_map, TypeCat.Fun.toFun_apply, Quiver.Hom.unop_op, whiskerLeft_app]
      conv =>
        arg 1; arg 1; arg 1; erw [TypeCat.Fun.mk_apply, NatTrans.comp_app]
        simp only [whiskerLeft_app,comp_obj, rightOp_obj, op_obj, flip_obj_obj]
      conv =>
        arg 2; arg 1; arg 1; erw [TypeCat.Fun.mk_apply, NatTrans.comp_app]
        simp only [whiskerRight_app, comp_obj, rightOp_obj, op_obj, flip_obj_obj, whiskerLeft_app,
          NatTrans.op_app, flip_map_app, prod.functor_obj_map, yoneda_obj_map]
      erw [comp_apply, comp_apply]
      simp only [ConcreteCategory.hom_ofHom]
      conv => arg 1; arg 2; erw [TypeCat.Fun.mk_apply, Category.comp_id]
      conv => arg 2; arg 2; erw [TypeCat.Fun.mk_apply, Category.comp_id]
      conv => arg 1; erw [TypeCat.ofHom_apply]
      conv => arg 2; erw [TypeCat.ofHom_apply]
      erw [Quiver.Hom.unop_op]
      apply prod.hom_ext
      · erw [Category.assoc, prod.map_fst, Category.comp_id, prod.map_fst]
        erw [Category.assoc, prod.map_fst, <- Category.assoc, prod.map_fst, Category.comp_id]
        rfl
      ·
        erw [Category.assoc, prod.map_snd, <- Category.assoc, prod.map_snd, Category.comp_id]
        erw [Category.assoc, prod.map_snd, Category.comp_id, prod.map_snd]
        rfl
  }

end

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  節末問題
-- ╚═════════════════════════════════════════════════════════════════════════

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.4.i
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.2.5 を双対化して、互いに左随伴な対と互いに右随伴な対を、自然変換を備えた反変関手の
-- 対として定義する問題で、statement を書くことが解答になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.4.ii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.4.6 を証明せよ。宣言は命題4.4.6 のセクションの `rightAdjoint₂`、
-- `parametrizedAdjunctionOfAdjunctions`、`rightAdjoint₂_adj`、`mutualRightAdjointFlipObj` である。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.4.iii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
反変冪集合関手 P : Setᵒᵖ → Set は、自分自身と互いに右随伴である。

P は例1.3.7(i) の関手で、集合 X を X の部分集合の集合に送り、写像 f を f による逆像に送る。

問題の後半（例2.1.6(i) を使って他の圏についての同様の例を見つけよ）は、どの例を選ぶかが解答に
含まれるので宣言を置かない。
-/

-- 反変冪集合関手 P : Setᵒᵖ → Set
def powersetOp : (Type u₁)ᵒᵖ ⥤ Type u₁ :=
  sorry

-- P は自分自身と互いに右随伴
def powersetOpRightOpAdjunction : powersetOp.{u₁}.rightOp ⊣ powersetOp :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.4.iv
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
(i) 双関手 Hom_∗ : Set_∗ᵒᵖ × Set_∗ → Set_∗ は、各 (X, x) ∈ Set_∗ について Hom_∗((X, x), −) が
左随伴を持ち、その左随伴を束ねた双関手 ∧ : Set_∗ × Set_∗ → Set_∗ とともに 2 変数随伴をなす。

Hom_∗((X, x), (Y, y)) は基点を保つ写像 (X, x) → (Y, y) の集合で、y に値を取る定値写像を基点と
する。Set_∗ は Mathlib の `Pointed` である。

(ii)（∧ が演習3.6.iii(iii) のスマッシュ積と同型であること）は、演習3.6.iii に宣言を置いていない
ので宣言を置かない。最後の問い（例4.4.18 の設定での同様の 2 変数随伴）は、便利な圏を宣言にして
いないので宣言を置かない。
-/

#check Pointed

-- Hom_∗ : Set_∗ᵒᵖ × Set_∗ → Set_∗
def pointedHom : Pointed.{u₁}ᵒᵖ ⥤ Pointed.{u₁} ⥤ Pointed.{u₁} :=
  sorry

-- ∧ : Set_∗ × Set_∗ → Set_∗
def pointedSmash : Pointed.{u₁} ⥤ Pointed.{u₁} ⥤ Pointed.{u₁} :=
  sorry

-- ∧ と Hom_∗ のなす 2 変数随伴
def pointedSmashHomAdjunction : TwoVariableAdjunction pointedSmash.{u₁} pointedHom pointedHom :=
  sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.4.v
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 加群の圏と鎖複体の圏の hom の双関手について変数ごとの随伴を定義する問題で、どの双関手を
-- 左随伴に取るかが解答に含まれるので宣言を置かない。

end Riehl
