import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# 自然変換が極限の間に誘導する射

自然変換 α : F ⟶ G が誘導する射 limit F ⟶ limit G を自分で定義し、その射と極限の脚との可換性を
証明するためのファイル。3.3 の復習で、節に対応しない話題なので解説資料はない。

Mathlib の `limMap`・`limMap_π` と名前がぶつからないように、名前空間 `Riehl.LimMap` に置く。
Mathlib の `lim.map α` は `limMap α` と定義されていて、`limit.map_π` は `limMap_π` の `limMap α` を
`lim.map α` に書き換えたものである。
-/

open CategoryTheory Limits

namespace Riehl.LimMap

universe v u

variable {J : Type v} [SmallCategory J] {C : Type u} [Category.{v} C]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 自然変換が誘導する射
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
極限を持つ図式 F, G : J → C と自然変換 α : F ⇒ G に対して、射 limit F → limit G で、すべての j に
ついて極限の脚 limit F → F j, limit G → G j と α_j : F j → G j のなす四角を可換にするものが定まる。
-/

#check @Cone.postcompose

-- F の錐 c ↦ 頂点が c の頂点、脚が c の脚と α の合成である G の錐
def postcompose {F G : J ⥤ C} (α : F ⟶ G) : Cone F ⥤ Cone G where
  obj s := {
    pt := s.pt
    π := s.π ≫ α
  }
  map {s t} σ := {
    hom := σ.hom
    w j := by dsimp; rw [<- σ.w]; simp
  }
  map_id s := by ext; simp
  map_comp {s t u} σ ε := by ext; simp

#check @Limits.limMap

-- α が誘導する射 limit F → limit G
noncomputable def limMap {F G : J ⥤ C} [HasLimit F] [HasLimit G] (α : F ⟶ G) :
    limit F ⟶ limit G :=
  limit.lift G ((postcompose α).obj (limit.cone F))

#check @Limits.limMap_π
#check @limit.map_π

-- limMap α と極限の脚の可換性
theorem limMap_π {F G : J ⥤ C} [HasLimit F] [HasLimit G] (α : F ⟶ G) (j : J) :
    limMap α ≫ limit.π G j = limit.π F j ≫ α.app j := by
  simp only [limMap]
  erw [limit.lift_π]
  simp only [postcompose]
  simp


end Riehl.LimMap
