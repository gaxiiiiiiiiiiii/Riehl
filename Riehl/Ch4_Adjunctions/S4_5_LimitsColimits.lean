import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Monad.Limits
import Riehl.Ch3_Limits.S3_8_LimitsColimits
import Riehl.Ch4_Adjunctions.S4_4_Multivariable
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# 4.5 随伴と極限・余極限

節の数学的な内容は同名の HTML にある。

載せない例と Remark: 系4.5.3（逆像と順像。`Set.preimage_iUnion`・`Set.preimage_iInter`・
`Set.image_iUnion`）、系4.5.4（テンソル積と直和。`TensorProduct.prodRight`）、系4.5.5（集合の演算と
基数の算術。`Equiv.prodSumDistrib`・`Equiv.arrowProdEquivProdArrow`・`Equiv.sumArrowEquivProdArrow`、
`mul_add`・`Cardinal.mul_power`・`Cardinal.power_add`）、系4.5.6（自由群と自由積）は、4.1 と 4.4 で
載せなかった例の随伴に定理4.5.2 を当てはめたものなので載せない。アーベル圏についての記述と
脚注13、系4.5.9 のうち加法性の部分、系4.5.10（テンソル積は右完全）、余反映的部分圏の記述
（`Coreflective`）、例4.5.13（反映的部分圏の例。`compHausToTop.reflective`・`GrpCat.abelianizeAdj`・
`sheafificationAdjunction`・`nerveAdjunction`）、系4.5.15（Cat は完備かつ余完備。Mathlib では
`Cat` の `HasLimits` と `HasColimits` のインスタンス）は載せない。
-/

open CategoryTheory Functor Opposite Limits

namespace Riehl

universe v u₁ u₂ u₃

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  本文の定義と主張
-- ╚═════════════════════════════════════════════════════════════════════════

section

variable {J : Type v} [SmallCategory J] {C : Type u₁} [Category.{v} C]
  {D : Type u₂} [Category.{v} D]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.5.1
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
小圏 J について、圏 C が J で添字づけられた図式の極限をすべて持つことは、定数図式関手
Δ : C → C^J が右随伴を持つことと同値であり、C が J で添字づけられた図式の余極限をすべて持つことは、
Δ が左随伴を持つことと同値である。

`F.IsLeftAdjoint` は F が右随伴を持つこと、`F.IsRightAdjoint` は F が左随伴を持つことである。

statement の項 := 本の記法
  (const J : C ⥤ J ⥤ C)    := Δ : C → C^J
-/

#check const

#check @Functor.IsLeftAdjoint
#check @hasLimitsOfShape_iff_isLeftAdjoint_const

-- C が J 型の極限をすべて持つ ⇔ Δ が右随伴を持つ
theorem hasLimitsOfShape_iff_isLeftAdjoint_const' :
    HasLimitsOfShape J C ↔ (const J : C ⥤ J ⥤ C).IsLeftAdjoint where
  mp H := by
    use lim; constructor
    refine {
      unit := {
        app c :=  limit.lift _ (constCone J c)
        naturality {c c'} f := by
          dsimp only [id_obj, comp_obj, lim_obj, Functor.id_map, Functor.comp_map, lim_map]
          erw [limit.lift_map]
          apply limit.hom_ext; intro j
          erw [Category.assoc, limit.lift_π, limit.lift_π]
          simp only [const_obj_obj, constCone_π, NatTrans.id_app, Category.comp_id,
            Cone.postcompose_obj_pt, Cone.postcompose_obj_π]
          erw [NatTrans.comp_app]; simp only [const_obj_obj, NatTrans.id_app, const_map_app]
          erw [Category.id_comp]
      }

      counit := {
        app F := {
          app j := limit.π F j
          naturality {j j'} f := by simp
        }
        naturality {F F'} σ := by
          ext j; dsimp only [comp_obj, lim_obj, const_obj_obj, id_obj, Functor.comp_map, lim_map,
            NatTrans.comp_app, const_map_app, Functor.id_map]
          rw [limMap_π]
      }

      left_triangle_components c := by
        ext j
        simp only [const_obj_obj, lim_obj, comp_obj, id_obj, NatTrans.comp_app, NatTrans.id_app]
        erw [const_map_app, limit.lift_π]; simp
      right_triangle_components F := by
        apply limit.hom_ext; intro j
        simp only [lim_obj, comp_obj, id_obj, lim_map, Category.id_comp]
        erw [limit.lift_map, limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app];
        simp only [Cone.postcompose_obj_pt, const_obj_obj, constCone_π, NatTrans.id_app]
        erw [Category.id_comp]
    }
  mpr H := by
    obtain ⟨lim, ⟨σ⟩⟩ := H.exists_rightAdjoint
    refine ⟨fun F => ⟨⟨{
      cone := {
        pt := lim.obj F
        π := σ.counit.app F
      }
      isLimit := {
        lift s := σ.homEquiv s.pt F s.π
        fac s j := by
          rw [σ.homEquiv_apply]
          simp only [comp_obj, Category.assoc]
          have E := congr_app (σ.counit_naturality s.π) j
          dsimp at E
          rw [E]; clear E
          have E := congr_app (σ.left_triangle_components s.pt) j
          dsimp at E
          rw [<- Category.assoc, E]
          simp
        uniq s m w := by
          simp only at m w
          apply (σ.homEquiv s.pt F).symm.injective
          simp only [Equiv.symm_apply_apply]
          ext j
          rw [σ.homEquiv_symm_apply, <- w j]
          simp
      }
    }⟩⟩⟩



#check @Functor.IsRightAdjoint
#check @hasColimitsOfShape_iff_isRightAdjoint_const

-- C が J 型の余極限をすべて持つ ⇔ Δ が左随伴を持つ
theorem hasColimitsOfShape_iff_isRightAdjoint_const' :
    HasColimitsOfShape J C ↔ (const J : C ⥤ J ⥤ C).IsRightAdjoint := sorry

/-
補足。C が J 型の極限をすべて持つとき、Δ の右随伴は極限関手 `lim` である。C が J 型の余極限を
すべて持つとき、Δ の左随伴は余極限関手 `colim` である。
-/

#check @constLimAdj

-- 随伴 Δ ⊣ lim
noncomputable def constLimAdj' [HasLimitsOfShape J C] :
    (const J : C ⥤ J ⥤ C) ⊣ lim := sorry

#check @colimConstAdj

-- 随伴 colim ⊣ Δ
noncomputable def colimConstAdj' [HasColimitsOfShape J C] :
    (colim : (J ⥤ C) ⥤ C) ⊣ const J := sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定理4.5.2
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
随伴 F ⊣ G（F : C → D, G : D → C）について、右随伴 G は D の任意の図式 K : J → D の極限を保存し、
左随伴 F は C の任意の図式 K : J → C の余極限を保存する。

Mathlib の宣言は、すべての形の図式についての保存をまとめた `PreservesLimitsOfSize` と
`PreservesColimitsOfSize` で述べている。
-/

variable {F : C ⥤ D} {G : D ⥤ C}

#check @Adjunction.functorialityLeftAdjoint


-- 錐 Δ c ⟶ K ⋙ G を 錐Δ (F c) ⟶ Kに転置する
-- F ⊣ G の転置 c ⟶ G d ≅ F c ⟶ d の応用
def transposeCone (σ : F ⊣ G) {K : J ⥤ D} (s : Cone (K ⋙ G)) : Cone K where
  pt := F.obj s.pt
  -- ((s.π : Δ ⟶ K ⋙ G) · F) ≫ (K · (ε : G ⋙ F ⟶ 𝟙 D))
  -- Δ (F c) ⟶ K
  π := (F.mapCone s).π ≫ K.whiskerLeft σ.counit

#check @Adjunction.rightAdjoint_preservesLimits

-- 右随伴は極限を保存する
theorem rightAdjoint_preservesLimit (σ : F ⊣ G) (K : J ⥤ D) : PreservesLimit K G where
  preserves {c} Hc := ⟨{
    lift s := σ.homEquiv s.pt c.pt (Hc.lift (transposeCone σ s))
    fac s j := by
      erw [σ.homEquiv_apply]
      simp only [comp_obj, mapCone_pt, mapCone_π_app, Category.assoc]
      erw [<- G.map_comp, Hc.fac]
      dsimp only [transposeCone, NatTrans.comp_app, const_obj_obj, comp_obj, mapCone_π_app,
        whiskerLeft_app]
      erw [G.map_comp, <- Category.assoc,  σ.unit_naturality]
      rw [Category.assoc, σ.right_triangle_components, Category.comp_id]
    uniq s m w := by
      erw [<- Equiv.symm_apply_eq]
      apply Hc.uniq (transposeCone σ s)
      intro j
      rw [σ.homEquiv_symm_apply]
      simp only [transposeCone, Category.assoc, NatTrans.comp_app, const_obj_obj, comp_obj,
        mapCone_π_app, whiskerLeft_app]
      erw [<- σ.counit_naturality, <- Category.assoc, <- map_comp, w j]
  }⟩



#check @Adjunction.leftAdjoint_preservesColimits

-- 左随伴は余極限を保存する
theorem leftAdjoint_preservesColimit (σ : F ⊣ G) (K : J ⥤ C) : PreservesColimit K F := sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.5.7
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
関手は、有限余極限を保存するとき右完全であるといい、有限極限を保存するとき左完全であるという。

有限極限は、対象も射も有限個である圏 J で添字づけられた図式の極限である。`FinCategory J` は
J の対象と射が有限個であることを表す。
-/

#check @PreservesFiniteLimits

-- 左完全
abbrev LeftExact (F : C ⥤ D) : Prop := PreservesFiniteLimits F

#check @PreservesFiniteColimits

-- 右完全
abbrev RightExact (F : C ⥤ D) : Prop := PreservesFiniteColimits F

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.5.8
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
アーベル圏の間の関手 F : A → B が左完全であることは、F が有限直和と核を保存することと同値であり、
このような F は、A の完全列 0 → A → A′ → A″ を B の完全列 0 → FA → FA′ → FA″ に送る。

アーベル圏の定義は付録の定義E.5.1 にあり、この節では定義されないので、宣言を置かない。Mathlib では、
加法的関手についての次の補題が、核の保存、有限極限の保存、完全列の保存の同値を述べている。
-/

#check @Functor.preservesFiniteLimits_tfae

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 系4.5.9
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
アーベル圏の間の随伴 F ⊣ G について、左随伴 F は右完全で、右随伴 G は左完全である。

本はこれを定義4.5.7 と定理4.5.2 から導いており、アーベル圏であることを使っていない。宣言は任意の
圏の間の随伴について述べる。
-/

-- 左随伴は右完全
theorem leftAdjoint_preservesFiniteColimits (σ : F ⊣ G) : PreservesFiniteColimits F := sorry


-- 右随伴は左完全
theorem rightAdjoint_preservesFiniteLimits (σ : F ⊣ G) : PreservesFiniteLimits G := sorry

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.5.11
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
余単位 ε : G ⋙ F ⇒ 1_D を持つ随伴 F ⊣ G（F : C → D, G : D → C）について、
(i) G が忠実であることは、すべての d ∈ D について ε_d がエピ射であることと同値である。
(ii) G が充満であることは、すべての d ∈ D について ε_d が分裂モノ射であることと同値である。
(iii) G が充満忠実であることは、ε が同型であることと同値である。

Mathlib の宣言は、それぞれの同値を向きごとに分けている。
-/

#check @Adjunction.counit_epi_of_R_faithful
#check @Adjunction.faithful_R_of_epi_counit_app

-- (i) G が忠実 ⇔ ε の各成分がエピ射
theorem faithful_iff_epi_counit_app (σ : F ⊣ G) :
    G.Faithful ↔ ∀ d, Epi (σ.counit.app d) where
  mp H d := ⟨by
    intro d' (g : d ⟶ d') (h : d ⟶ d') E
    apply G.map_injective
    apply (σ.homEquiv (G.obj d) d').symm.injective
    rw [σ.homEquiv_symm_apply, σ.homEquiv_symm_apply]
    rw [σ.counit_naturality g, σ.counit_naturality h, E]
  ⟩
  mpr H := ⟨by
    intro d d' f g E
    apply (H d).left_cancellation f g
    erw [<- σ.counit_naturality, <- σ.counit_naturality, E]
  ⟩



#check @Adjunction.counit_isSplitMono_of_R_full
#check @Adjunction.full_R_of_isSplitMono_counit_app

-- (ii) G が充満 ⇔ ε の各成分が分裂モノ射
theorem full_iff_isSplitMono_counit_app (σ : F ⊣ G) :
    G.Full ↔ ∀ d, IsSplitMono (σ.counit.app d) where
  mp H d := ⟨⟨{
    retraction := G.preimage (σ.unit.app (G.obj d))
    id := by
      apply (σ.homEquiv (G.obj d) (F.obj (G.obj d))).injective
      erw [σ.homEquiv_apply, σ.homEquiv_apply, G.map_id, Category.comp_id]
      rw [map_comp, <- Category.assoc, σ.right_triangle_components, Category.id_comp]
      rw [G.map_preimage]
  }⟩⟩
  mpr H := ⟨by
    intro d d' f
    have ⟨g, Hg⟩ := H d
    use g ≫ F.map f ≫ σ.counit.app d'
    apply (σ.homEquiv (G.obj d) d').symm.injective
    rw [σ.homEquiv_symm_apply, σ.homEquiv_symm_apply]
    erw [σ.counit_naturality, <- Category.assoc, Hg, Category.id_comp]
  ⟩


#check @Adjunction.instIsIsoAppCounitOfFullOfFaithful



#check @Adjunction.counit_isIso_of_R_fully_faithful
#check @Adjunction.fullyFaithfulROfIsIsoCounit

-- (iii) G が充満忠実 ⇔ ε が同型
theorem full_and_faithful_iff_isIso_counit (σ : F ⊣ G) :
    G.Full ∧ G.Faithful ↔ IsIso σ.counit where
  mp H := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    obtain ⟨H1, H2⟩ := H
    have epi := σ.counit_epi_of_R_faithful d
    have mono := σ.counit_isSplitMono_of_R_full d
    rcases mono with ⟨⟨inv, map_inv⟩⟩
    use inv, map_inv
    apply epi.left_cancellation
    rw [<- Category.assoc, map_inv]
    simp
  mpr H := by
    rcases H with ⟨inv, map_inv, inv_map⟩
    constructor
    · rw [full_iff_isSplitMono_counit_app σ]
      intro d
      constructor; constructor
      use inv.app d
      exact congr_app map_inv d
    · rw [faithful_iff_epi_counit_app σ]
      intro d; constructor
      intro d' f g E
      have Ed := congr_app inv_map d
      simp only [id_obj, NatTrans.comp_app, comp_obj, NatTrans.id_app] at Ed
      rw [<- Category.id_comp f, <- Category.id_comp g]
      erw [<- Ed, Category.assoc, Category.assoc, E]

end

section

variable {J : Type v} [SmallCategory J] {C : Type u₁} [Category.{v} C]
  {D : Type u₂} [Category.{v} D]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定義4.5.12
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
圏 C の反映的部分圏とは、充満部分圏 D であって、包含 D ↪ C が左随伴 L : C → D を持つものである。
L を反映関手または局所化と呼ぶ。

本は充満部分圏 D を C での像と同一視し、包含に記号を付けない。ここでは包含を充満忠実関手
i : D → C で表し、反映的であることを i についての条件として書く。`reflector i` は反映関手 L、
`reflectorAdjunction i` は随伴 L ⊣ i である。
-/

#check Reflective
#check @reflector
#check @reflectorAdjunction

-- 反映的部分圏の包含
class Reflective' (i : D ⥤ C) extends i.Full, i.Faithful where
  -- 反映関手
  L : C ⥤ D
  -- 随伴 L ⊣ i
  σ : L ⊣ i

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 命題4.5.14
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
D ↪ C が反映的部分圏ならば、
(i) 包含 D ↪ C はすべての極限を創出する。
(ii) D の図式 K : J → D を C の図式と見たものが C で余極限を持つならば、K は D で余極限を持ち、
    それは C での余極限に反映関手 L を適用して得られる。

(i) は、本では系5.6.6 で証明される。Mathlib では、モナド的な関手についての `monadicCreatesLimits`
から得られる。

(ii) は、K ⋙ i の余錐 c から K の頂点 Lc の余錐を作る構成、c が余極限錐ならばその余錐も
余極限錐であること、D が J 型の余極限をすべて持つことの 3 つに分ける。

statement の項 := 本の記法
  K ⋙ i    := D の図式 K を C の図式と見たもの
-/

#check @CreatesLimit
#check @monadicCreatesLimits

-- (i) 包含 i は極限を創出する
@[instance_reducible]
noncomputable def createsLimitOfReflective (i : D ⥤ C) [Reflective i] (K : J ⥤ D) :
    CreatesLimit K i where
  reflects {c} Hc := ⟨{
    lift s := i.preimage (Hc.lift ( i.mapCone s))
    fac s j := by
      apply i.map_injective
      rw [i.map_comp, i.map_preimage]
      exact  Hc.fac (i.mapCone s) j
    uniq s m w := by
      apply i.map_injective
      rw [i.map_preimage]
      rw [<- Hc.uniq (i.mapCone s)]
      intro j; simp only [mapCone_pt, comp_obj, mapCone_π_app]
      rw [<- map_comp, w]
  }⟩
  lifts c Hc := {
    liftedCone := (Cone.postcompose (K.whiskerLeft ((reflectorAdjunction i).counit))).obj
      ((reflector i).mapCone c)
    validLift := by
      apply Cone.ext ?_ ?_
      · have inv_hom_id : (reflectorAdjunction i).unit.app c.pt ≫
            Hc.lift (i.mapCone (transposeCone (reflectorAdjunction i) c)) = 𝟙 c.pt := by {
          apply Hc.hom_ext
          intro j
          simp only [id_obj, comp_obj, Category.id_comp]
          erw [Category.assoc, Hc.fac]
          dsimp [transposeCone]
          rw [map_comp, (reflectorAdjunction i).unit_naturality_assoc]
          rw [Adjunction.right_triangle_components]
          simp
        }
        refine {
          hom := Hc.lift (i.mapCone (transposeCone (reflectorAdjunction i) c))
          inv := (reflectorAdjunction i).unit.app c.pt
          inv_hom_id := inv_hom_id
          hom_inv_id := by
            set hom :=  Hc.lift (i.mapCone (transposeCone (reflectorAdjunction i) c))
            set inv := (reflectorAdjunction i).unit.app c.pt
            erw [<- i.map_preimage (hom ≫ inv),
              <- i.map_preimage (𝟙 (i.obj ((reflector i).obj c.pt)))]
            congr 1
            apply ((reflectorAdjunction i).homEquiv c.pt ((reflector i).obj c.pt)).injective
            erw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
            simp only [comp_obj, preimage_id, CategoryTheory.Functor.map_id, Category.comp_id]
            erw [i.map_preimage, <- Category.assoc, inv_hom_id, Category.id_comp]
        }
      · intro j
        dsimp only [mapCone_pt, Cone.postcompose_obj_pt, const_obj_obj, comp_obj, mapCone_π_app,
          Cone.postcompose_obj_π, NatTrans.comp_app, whiskerLeft_app]
        rw [<- i.map_preimage (i.map ((reflector i).map (c.π.app j) ≫
          (reflectorAdjunction i).counit.app (K.obj j)))]
        erw [<- i.map_preimage
          (Hc.lift (i.mapCone (transposeCone (reflectorAdjunction i) c)) ≫ c.π.app j)]
        congr 1
        apply ((reflectorAdjunction i).homEquiv c.pt (K.obj j)).injective
        erw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
        rw [map_comp, i.map_preimage]
        erw [(reflectorAdjunction i).unit_naturality_assoc,
          (reflectorAdjunction i).right_triangle_components]
        erw [i.map_preimage, Hc.fac]
        simp only [comp_obj, Category.comp_id, mapCone_pt, mapCone_π_app]
        dsimp only [transposeCone, NatTrans.comp_app, const_obj_obj, comp_obj, mapCone_π_app,
          whiskerLeft_app]
        erw [map_comp, (reflectorAdjunction i).unit_naturality_assoc,
          Adjunction.right_triangle_components]
        simp
  }


-- K ⋙ i の余錐 c から作る、K の頂点 Lc の余錐
noncomputable def reflectorCocone (i : D ⥤ C) [Reflective i] {K : J ⥤ D} (c : Cocone (K ⋙ i)) :
    Cocone K where
  pt := (reflector i).obj c.pt
  ι := K.whiskerLeft (inv (reflectorAdjunction i).counit) ≫  ((reflector i).mapCocone c).ι


-- c が余極限錐ならば、c から作った K の余錐も余極限錐
noncomputable def isColimitReflectorCocone (i : D ⥤ C) [Reflective i] {K : J ⥤ D} {c : Cocone (K ⋙ i)}
    (Hc : IsColimit c) : IsColimit (reflectorCocone i c) where
  desc s := (reflector i).map (Hc.desc (i.mapCocone s)) ≫ (reflectorAdjunction i).counit.app s.pt
  fac s j := by
    simp only [reflectorCocone, NatTrans.comp_app, comp_obj, const_obj_obj, whiskerLeft_app,
      NatIso.isIso_inv_app, id_obj, mapCocone_ι_app, mapCocone_pt, Category.assoc,
      IsIso.inv_comp_eq]
    erw [<- map_comp_assoc, Hc.fac, Adjunction.counit_naturality]
  uniq s m w := by
    simp only [reflectorCocone, NatTrans.comp_app, comp_obj, const_obj_obj, whiskerLeft_app,
      NatIso.isIso_inv_app, id_obj, mapCocone_ι_app] at m w
    have E :=  Hc.uniq (i.mapCocone s) ((reflectorAdjunction i).unit.app c.pt ≫ i.map m)
    rw [<- E]<;> clear E;
    · simp only [mapCocone_pt, comp_obj, map_comp]
      erw [Category.assoc, Adjunction.counit_naturality]
      erw [Adjunction.left_triangle_components_assoc]
    · intro j; simp only [comp_obj, mapCocone_pt, mapCocone_ι_app]
      rw [<- w j, map_comp, map_comp, <- Category.assoc]
      congr 1
      rw [<- (reflectorAdjunction i).unit_naturality]
      congr 1
      rw [Functor.map_inv]
      apply IsIso.eq_inv_of_inv_hom_id
      rw [Adjunction.right_triangle_components]
      simp




#check @hasColimitsOfShape_of_reflective

-- C が J 型の余極限をすべて持つならば、D も持つ
theorem hasColimitsOfShape_of_reflective' (i : D ⥤ C) [Reflective i]
    [HasColimitsOfShape J C] : HasColimitsOfShape J D :=
  ⟨fun K => ⟨_, isColimitReflectorCocone i (colimit.isColimit (K ⋙ i))⟩⟩






end

-- ╔═════════════════════════════════════════════════════════════════════════
-- ║  節末問題
-- ╚═════════════════════════════════════════════════════════════════════════

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.i
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 終圏へのただ 1 つの関手 ! : C → 𝟙 が左随伴または右随伴を持つ条件を答える問題で、statement を
-- 書くことが解答になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.ii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 定数図式関手 Δ : C → C^J の左随伴と右随伴について、随伴の単位と余単位を記述する問題で、
-- statement を書くことが解答になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.iii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 系4.5.4、系4.5.5、系4.5.6 などの具体的な状況を選び、定理4.5.2 が同型であると示す比較射を
-- 記述する問題で、どの状況を選ぶかと statement を書くことが解答になるので宣言を置かない。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.iv
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
G : D → C が左随伴 F を持ち、D と C が J で添字づけられた極限をすべて持つならば、
図式 K : J → D を G(limit K) に送る関手 D^J → C と、K を limit (K ⋙ G) に送る関手 D^J → C は
自然同型である。

本は、次の 3 つの随伴がなす四角形から、右随伴が極限を保存することを論じさせる。四角形から
得られるのは、この自然同型である。

- 命題4.5.1  `constLimAdj : (const J : C ⥤ J ⥤ C) ⊣ lim`
- 命題4.3.3  `Adjunction.comp : F ⊣ G → F' ⊣ G' → F ⋙ F' ⊣ G' ⋙ G`
- 命題4.3.7  `Adjunction.whiskerRight :
    F ⊣ G → (whiskeringRight J C D).obj F ⊣ (whiskeringRight J D C).obj G`

statement の項 := 本の記法
  lim ⋙ G                              := K ↦ G(limit K)
  (whiskeringRight J D C).obj G ⋙ lim  := K ↦ limit (K ⋙ G)
-/
#check whiskeringRight
section

variable {J : Type v} [SmallCategory J] {C : Type u₁} [Category.{v} C]
  {D : Type u₂} [Category.{v} D]

variable {F : C ⥤ D} {G : D ⥤ C}

noncomputable def limCompRightAdjointIso (σ : F ⊣ G) [HasLimitsOfShape J C] [HasLimitsOfShape J D]:
    PreservesLimitsOfShape J G := by
  let a := σ.comp (constLimAdj (C := D) (J := J))
  let b := (constLimAdj (C := C) (J := J)).comp (Adjunction.whiskerRight J σ)
  let τ := conjugateIsoEquiv b a (Functor.compConstIso J F)
  -- have Hτ (K : J ⥤ D) (j : J) : τ.hom.app K ≫ G.map (limit.π K j) = limit.π (K ⋙ G) j := by
  --   simp [τ, a, b, conjugateIsoEquiv, conjugateEquiv_apply_app]
  --   simp only [← Functor.map_comp, limMap_π, limMap_π_assoc]
  --   simp [constLimAdj]
  refine {
    preservesLimit {K} := {
      preserves {c} Hc := ⟨by
        let e : limit K ≅ c.pt := (limit.isLimit K).conePointUniqueUpToIso Hc
        let φ : limit (K ⋙ G) ≅ G.obj c.pt := τ.app K ≪≫ G.mapIso e
        apply IsLimit.ofIsoLimit (limit.isLimit (K ⋙ G))
        apply Cone.ext φ ?_
        intro j
        simp only [φ, e, limit.cone_π, Iso.trans_hom, Iso.app_hom, mapIso_hom, mapCone_π_app,
          Category.assoc]
        rw [← G.map_comp, IsLimit.conePointUniqueUpToIso_hom_comp, limit.cone_π]
        simp only [limit.cone_x, const_obj_obj, comp_obj, lim_obj, conjugateIsoEquiv_apply_hom,
          conjugateEquiv_apply_app, whiskeringRight_obj_obj, Adjunction.comp_unit_app,
          Functor.comp_map, lim_map, Adjunction.comp_counit_app, whiskeringRight_obj_map,
          Category.assoc, τ, b, a]
        rw [<- map_comp, limMap_π, <- map_comp, limMap_π_assoc, <- map_comp]
        simp [constLimAdj]
      ⟩
    }
  }



end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.v
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
C が完備ならば、F を limit (i ↦ limit F(i, -)) に送る関手 C^{I×J} → C と、
F を limit (j ↦ limit F(-, j)) に送る関手 C^{I×J} → C は自然同型である。

3.8 の (3.8.2) のセクションの `limJCompLimIsoLimICompLim` と同じ主張で、命題4.5.1 を使って
証明し直す。`limJ I J C` と `limI I J C` は (3.8.2) のセクションの関手である。宣言は、C が完備で
あることの代わりに、I 型の極限と J 型の極限を持つことを仮定する。

statement の項 := 本の記法
  limJ I J C ⋙ lim    := F ↦ limit (i ↦ limit F(i, -))
  limI I J C ⋙ lim    := F ↦ limit (j ↦ limit F(-, j))
-/

section

variable (I J : Type v) [SmallCategory I] [SmallCategory J] (C : Type u₁) [Category.{v} C]
#print limI
-- (F ↦ limit (i ↦ limit F(i, -))) ≅ (F ↦ limit (j ↦ limit F(-, j)))
noncomputable def limJCompLimIsoLimICompLimOfConstLimAdj [HasLimitsOfShape I C]
    [HasLimitsOfShape J C] : limJ I J C ⋙ lim ≅ limI I J C ⋙ lim := sorry

end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.vi
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
C の射 f : x → y がモノ射であることは、上辺と左辺が 1_x、右辺と下辺が f の四角形が引き戻しである
ことと同値である。したがって、随伴 F ⊣ G（F : C → D, G : D → C）について、右随伴 G は D の
モノ射をモノ射に送り、左随伴 F は C のエピ射をエピ射に送る。
-/

section

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]

#check @mono_iff_isPullback

-- f がモノ射 ⇔ 1_x, 1_x, f, f の四角形が引き戻し
theorem mono_iff_isPullback' {x y : C} (f : x ⟶ y) :
    Mono f ↔ IsPullback (𝟙 x) (𝟙 x) f f where
  mp H := by
    apply IsPullback.mk' (by simp) (by simp)
    intro c g h E
    use g; simp only [Category.comp_id, true_and]
    apply H.right_cancellation _ _ E
  mpr H := by
    constructor
    intro c g h E
    rw [<- H.lift_fst g h E, H.lift_snd g h E]



variable {F : C ⥤ D} {G : D ⥤ C}

#check @Functor.preservesMonomorphisms_of_adjunction

-- 右随伴はモノ射を保存する
theorem rightAdjoint_map_mono (σ : F ⊣ G) {x y : D} (f : x ⟶ y) [Hf : Mono f] :
    Mono (G.map f) where
  right_cancellation := by
    intro c g h E
    apply (σ.homEquiv c x).symm.injective
    rw [σ.homEquiv_symm_apply, σ.homEquiv_symm_apply]
    apply Hf.right_cancellation
    rw [Category.assoc, <- σ.counit_naturality]
    rw [Category.assoc, <- σ.counit_naturality]
    rw [<- map_comp_assoc, <- map_comp_assoc, E]

#check @Functor.preservesEpimorphisms_of_adjunction

-- 左随伴はエピ射を保存する
theorem leftAdjoint_map_epi (σ : F ⊣ G) {x y : C} (f : x ⟶ y) [Hf : Epi f] :
    Epi (F.map f) where
  left_cancellation := by
    intro d g h E
    apply (σ.homEquiv y d).injective
    rw [σ.homEquiv_apply, σ.homEquiv_apply]
    apply Hf.left_cancellation
    rw [<- σ.unit_naturality_assoc, <- σ.unit_naturality_assoc]
    rw [<- map_comp, E, map_comp]
end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.vii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
2 変数随伴の左随伴 F : A × B → C について、各 a ∈ A に対して関手 F(a, -) : B → C は B の任意の
図式の余極限を保存し、各 b ∈ B に対して関手 F(-, b) : A → C は A の任意の図式の余極限を保存する。

F が積圏 A × B での余極限を保存するとは限らないことを示す例を見つける部分は、どの例を選ぶかが
解答に含まれるので宣言を置かない。2 つの右随伴 G と H についての保存の結果を定式化する部分は、
statement を書くことが解答になるので宣言を置かない。

statement の項 := 本の記法
  F.obj a         := F(a, -)
  F.flip.obj b    := F(-, b)
-/

section

variable {J : Type v} [SmallCategory J] {A : Type u₁} [Category.{v} A]
  {B : Type u₂} [Category.{v} B] {C : Type u₃} [Category.{v} C]

variable {F : A ⥤ B ⥤ C} {G : Aᵒᵖ ⥤ C ⥤ B} {H : Bᵒᵖ ⥤ C ⥤ A}

-- F(a, -) は余極限を保存する
theorem TwoVariableAdjunction.preservesColimit_obj (σ : TwoVariableAdjunction F G H) (a : A)
    (K : J ⥤ B) : PreservesColimit K (F.obj a) where
  preserves {c} Hc := ⟨by
    rcases σ with ⟨⟨σ, Hσ⟩, _⟩
    let H := ((σ a).leftAdjoint_preservesColimits.preservesColimitsOfShape (J := J))
    exact ((H.preservesColimit (K := K)).preserves Hc).some
  ⟩


-- F(-, b) は余極限を保存する
theorem TwoVariableAdjunction.preservesColimit_flip_obj (σ : TwoVariableAdjunction F G H) (b : B)
    (K : J ⥤ A) : PreservesColimit K (F.flip.obj b) where
  preserves {c} Hc := ⟨by
    rcases σ with ⟨_, ⟨σ, Hσ⟩⟩
    let H := (σ b).leftAdjoint_preservesColimits.preservesColimitsOfShape (J := J)
    exact ((H.preservesColimit (K := K)).preserves Hc).some
  ⟩


end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.viii
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 補題4.5.11 を証明せよ。宣言は補題4.5.11 のセクションの `faithful_iff_epi_counit_app`、
-- `full_iff_isSplitMono_counit_app`、`full_and_faithful_iff_isIso_counit` である。

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.ix
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
反映的部分圏 D ↪ C と反映関手 L : C → D、随伴 L ⊣ i の単位 η について、
(i) `(L ⋙ i).whiskerLeft η = whiskerRight η (L ⋙ i)` であり、`whiskerRight η L` は同型である。
(ii) 対象 c ∈ C が D のある対象と同型であることは、η_c が同型であることと同値である。
(iii) 対象 c ∈ C が D のある対象と同型であることは、Lf が同型であるような C のすべての射
    f : a → b について、f を前に合成する写像 Hom(b, c) → Hom(a, c) が全単射であることと同値である。

本は包含 i : D → C を省略して、(i) の等式を ηL = Lη と書いている。
-/

section

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  (i : D ⥤ C) [Reflective i]

#check @unit_obj_eq_map_unit

-- (i) (L ⋙ i) η =  η(L ⋙ i)
theorem whiskerLeft_unit_eq_whiskerRight_unit :
    (reflector i ⋙ i).whiskerLeft (reflectorAdjunction i).unit =
      Functor.whiskerRight (reflectorAdjunction i).unit (reflector i ⋙ i) := by
  ext c; simp only [comp_obj, id_obj, whiskerLeft_app, whiskerRight_app, Functor.comp_map]
  let σ := (reflectorAdjunction i).homEquiv (i.obj ((reflector i).obj c)) ((reflector i).obj (i.obj ((reflector i).obj c)))
  apply σ.symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]; clear σ
  rw [Adjunction.left_triangle_components, Adjunction.counit_naturality]
  apply Mono.right_cancellation (f := (reflectorAdjunction i).counit.app (((reflector i).obj c)))
  simp

#check Adjunction.whiskerRight_unit_iso_of_R_fully_faithful


-- (i) η L は同型、逆は i ε
theorem isIso_whiskerRight_unit_reflector :
    IsIso (Functor.whiskerRight (reflectorAdjunction i).unit (reflector i)) := by
  use (reflector i).whiskerLeft (reflectorAdjunction i).counit
  constructor
  · ext; simp
  · ext c
    apply Mono.right_cancellation (f := (reflectorAdjunction i).counit.app ((reflector i).obj c))
    simp


#check @Functor.essImage.unit_isIso
#check @Adjunction.mem_essImage_of_unit_isIso

-- (ii) c が D のある対象と同型 ⇔ η_c が同型
theorem exists_iso_obj_iff_isIso_unit_app (c : C) :
    i.essImage c ↔ IsIso ((reflectorAdjunction i).unit.app c) where
  mp H := by
    let σ := H.choose_spec.some
    set d := H.choose
    let inv : (reflector i ⋙ i).obj c ⟶ (𝟭 C).obj c :=
      i.map ((reflector i).map σ.inv ≫ (reflectorAdjunction i).counit.app d) ≫ σ.hom
    use inv
    dsimp only [comp_obj, id_obj, inv]; clear inv; constructor
    · erw [i.map_comp, <- Category.assoc, (reflectorAdjunction i).unit_naturality_assoc]
      rw [Adjunction.right_triangle_components]; simp
    · simp only [map_comp, Category.assoc]
      rw [<- (reflectorAdjunction i).unit_naturality]
      have E : i.map ((reflectorAdjunction i).counit.app d) ≫ (reflectorAdjunction i).unit.app (i.obj d) = 𝟙 _ := by
        apply Mono.right_cancellation (f := i.map ((reflectorAdjunction i).counit.app d))
        simp
      rw [<- Category.assoc (i.map ((reflectorAdjunction i).counit.app d)), E]
      simp
  mpr H := by
    use (reflector i).obj c; constructor
    exact (asIso ((reflectorAdjunction i).unit.app c)).symm

-- (iii) c が D のある対象と同型 ⇔ L が同型に送るすべての f について、f を前に合成する写像が全単射
theorem exists_iso_obj_iff_bijective_precomp (c : C) :
    i.essImage c ↔
      ∀ {a b : C} (f : a ⟶ b), IsIso ((reflector i).map f) →
        Function.Bijective (fun g : b ⟶ c => f ≫ g) where
  mp H := by
    let σ := H.choose_spec.some
    set d := H.choose
    intro a b f Hf
    constructor
    · intro g h E; simp only at E
      apply Mono.right_cancellation (f := σ.inv)
      apply ((reflectorAdjunction i).homEquiv b d).symm.injective
      rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
      apply Epi.left_cancellation (f := ((reflector i).map f))
      rw [<- map_comp_assoc, <- Category.assoc, E]; simp
    · intro g; simp only
      let h : b ⟶ c := by {
        apply (reflectorAdjunction i).unit.app b ≫ i.map _ ≫ σ.hom
        apply inv ((reflector i).map f) ≫ _
        apply (reflector i).map _ ≫ (reflectorAdjunction i).counit.app d
        apply g ≫ σ.inv
      }
      use h; simp only [id_obj, comp_obj, map_comp, Category.assoc, Functor.map_inv, h]
      rw [<- Adjunction.unit_naturality_assoc, IsIso.hom_inv_id_assoc]
      rw [Adjunction.unit_naturality_assoc, Adjunction.unit_naturality_assoc]
      rw [Adjunction.right_triangle_components_assoc]
      simp
  mpr H := by
    use (reflector i).obj c; constructor
    let f :=  (reflectorAdjunction i).unit.app c
    have Hf : IsIso ((reflector i).map f) :=
      NatIso.isIso_app_of_isIso ((whiskerRight (reflectorAdjunction i).unit (reflector i))) c
    have H := H f Hf
    rcases H with ⟨H1, H2⟩
    specialize H2 (𝟙 c)
    have Hg := H2.choose_spec
    set g := H2.choose
    refine ⟨g, f, ?_, Hg⟩
    simp only [f] at ⊢ Hg
    apply ((reflectorAdjunction i).homEquiv (i.obj ((reflector i).obj c)) ((reflector i).obj c)).symm.injective
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
    rw [map_comp, Category.assoc, Adjunction.left_triangle_components]
    rw [(reflector i).map_id, Category.id_comp, Category.comp_id]
    apply Epi.left_cancellation (f := ((whiskerRight (reflectorAdjunction i).unit (reflector i)).app c))
    dsimp only [comp_obj, id_obj, whiskerRight_app]
    rw [Adjunction.left_triangle_components]
    erw [<- map_comp, Hg]
    simp
end

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習4.5.x
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 反映的部分圏の包含がすべての余極限を創出するとは限らないことを示す例を見つける問題で、どの例を
-- 選ぶかが解答に含まれるので宣言を置かない。

end Riehl
