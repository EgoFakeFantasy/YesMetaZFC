import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCut
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRecover

/-! # 把同层的传递小集编成有界关系

将内部单射反转为全域满射。未编号的位置可以重复表示任一元素；
塌缩不要求该关系外延。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ dj_window_surject_l (le : Dj_window_domain_d A η E)
    (ke : M.mem κ E) (te : M.mem T E) (ne : ∃ x, M.mem x T) (fe : M.mem f E)
    (inj : M.IsSetInjectionFromTo I f T κ) :
    ∃ g, M.mem g E ∧ Fn0_d κ T g ∧ ∀ x, M.mem x T → ∃ i, M.mem i κ ∧ Rd_entry_d i x g := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 1) (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => f⟩
  have read v i : φ.denote ρ v i ↔ ∀ w, M.mem w T → Rd_entry_d w i f → w = v := by
    simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨g,ge,fn,sel⟩ := le.select ke te φ ρ (Fin.cases te (fun _ => fe)) (by
    intro i _
    by_cases hit : ∃ x, M.mem x T ∧ Rd_entry_d x i f
    · obtain_dep ⟨x,xt,xi⟩ := hit
      exact ⟨x,xt,(read x i).mpr fun w _ wi => inj.2 w x i wi xi⟩
    obtain_dep ⟨v,vt⟩ := ne
    exact ⟨v,vt,(read v i).mpr fun w wt wi => (hit ⟨w,wt,wi⟩).elim⟩)
  refine ⟨g,ge,fn,?_⟩
  intro x xt
  obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x xt
  obtain_dep ⟨v,_,iv⟩ := fn.2.1 i ik
  exact ⟨i,ik,((read v i).mp (sel i v iv) x xt xi).symm ▸ iv⟩

theoremₛ dj_window_number_l (le : Dj_window_domain_d A η E)
    (ke : M.mem κ E) (te : M.mem T E) (tr : M.TransitiveSet T)
    (ne : ∃ x, M.mem x T) (fe : M.mem f E) (inj : M.IsSetInjectionFromTo I f T κ) :
    ∃ R g, M.mem R E ∧ M.IsSetRelationOn I R κ ∧ Wc_map_d κ R T g := by
  obtain_dep ⟨g,ge,fn,onto⟩ := dj_window_surject_l Z le ke te ne fe inj
  obtain_dep ⟨Q,qe,sq⟩ := ja_prod_l k (le.closed).1 ke ke
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 5)
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
            (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (.mem (.bound 1) .newest)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases T (fun _ => g)),fun _ => g⟩
  have sat z : φ.denote ρ z ↔ ∃ i, M.mem i κ ∧ ∃ j, M.mem j κ ∧ KPair_d M z i j ∧
      ∃ x, M.mem x T ∧ ∃ y, M.mem y T ∧ Rd_entry_d i x g ∧ Rd_entry_d j y g ∧ M.mem x y := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨R,re,read⟩ := le.sep qe φ ρ (Fin.cases ke (Fin.cases te (fun _ => ge)))
  have rel : M.IsSetRelationOn I R κ := by
    constructor
    · intro z zr
      obtain_dep ⟨i,_,j,_,ij⟩ := (sq z).mp ((read z).mp zr).1
      exact ⟨i,j,ij⟩
    · rintro i j ⟨z,ij,zr⟩
      obtain_dep ⟨a,ak,b,bk,ab⟩ := (sq z).mp ((read z).mp zr).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij ab
      exact ⟨ak,bk⟩
  refine ⟨R,g,re,rel,tr,fn,onto,?_⟩
  intro a ak x xt ax y yt
  constructor
  · intro yx
    obtain_dep ⟨b,bk,by'⟩ := onto y yt
    obtain ⟨z,ba⟩ := (kp_pair_l k).total b a
    exact ⟨b,bk,⟨z,ba,(read z).mpr ⟨(sq z).mpr ⟨b,bk,a,ak,ba⟩,
      (sat z).mpr ⟨b,bk,a,ak,ba,y,yt,x,xt,by',ax,yx⟩⟩⟩,by'⟩
  · rintro ⟨b,_,⟨z,ba,zr⟩,by'⟩
    obtain_dep ⟨u,_,v,_,uv,s,_,t,_,us,vt,st⟩ := (sat z).mp ((read z).mp zr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ba uv
    have ff := (fn0_function_l k fn).1.2
    exact (ff b s y us by') ▸ (ff a t x vt ax) ▸ st

/-! # 低参数统一降到 ζ 上的关系

方块前段若已下降到 E 的真元素，任何以此为谓词构造的集合都在
某个 E 内的 ζ 关系所生成的相对层中。号表必须在 E 内，不能只用外部大小。
-/

theoremₛ dj_window_parameter_l (oe : M.IsOrdinal η) (le : Dj_window_domain_d A η E)
    (ze : M.mem ζ η)
    (num : ∀ D, M.mem D E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f D ζ)
    (be : M.mem B E) :
    ∃ R, M.mem R E ∧ M.IsSetRelationOn I R ζ ∧ Ja_member_d R B ∧
      ∀ x, Ja_member_d B x → Ja_member_d R x := by
  obtain_dep ⟨T,te,tr,bt⟩ := le.enclose be
  obtain_dep ⟨f,fe,inj⟩ := num T te
  obtain_dep ⟨R,g,re,rel,code⟩ := dj_window_number_l Z le (le.low ζ ze)
    te tr ⟨B,bt⟩ fe inj
  let N := ja_model_l Z R
  have im := (ja_class_l Z R).inner_l
  have zn := ja_member_ordinal_l Z R (oe.mem ze)
  obtain_dep ⟨D,dt⟩ := wc_recover_l (ja_model_zf_l Z R) Z
    (Subtype.val : N.Domain → M.Domain) im.inj im.full
    (a := ⟨ζ,zn⟩) (R := ⟨R,ja_relation_self_l Z (oe.mem ze) rel⟩) code
  have tn : Ja_member_d R T := dt ▸ D.property
  have bn := tn.transitive_l Z bt
  refine ⟨R,re,rel,bn,?_⟩
  rintro x ⟨a,L,oa,ll,xl⟩
  let i : N.Domain := ⟨a,ja_member_ordinal_l Z R oa⟩
  let p : N.Domain := ⟨B,bn⟩
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l (ZF.models_kpi_l (ja_model_zf_l Z R)) p i
  have raw : Ja_value_d B a W.val := Ja_value_d.image_l (M := N) (N := M)
    Subtype.val im.inj im.full (A := p) (a := i) (Y := W) lw
  exact W.property.transitive_l Z ((ja_value_unique_l K ll raw) ▸ xl)

theoremₛ Spred_s1map_d.window_parameter_l
    (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S)
    (h : Spred_s1map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X)
    (oe : M.IsOrdinal η) (ee : Rd_entry_d γ η j) (zz : Rd_entry_d ζ ζ j)
    (fix : ∀ x, M.mem x ζ → Rd_entry_d x x j)
    (le : Dj_window_domain_d A η E) (rel : M.IsSetRelationOn I A η) (ba : Rd_entry_d B A j)
    (ze : M.mem ζ η) (ey : M.MemberSubset E Y)
    (num : ∀ D, M.mem D E → ∃ f, M.mem f E ∧ M.IsSetInjectionFromTo I f D ζ) :
    (γ = η ∧ B = A) ∨ (M.mem γ η ∧ M.mem B E ∧
      ∃ P, M.mem P E ∧ M.IsSetRelationOn I P ζ ∧ Ja_member_d P B ∧
        ∀ x, Ja_member_d B x → Ja_member_d P x) := by
  have low ξ (xe : M.mem ξ η) : ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f ξ ζ := by
    obtain_dep ⟨f,fe,inj⟩ := num ξ (le.low ξ xe)
    exact ⟨f,ey f fe,inj⟩
  rcases h.window_cut_l Z sx sy tx ty cl oe ee zz fix low le rel ba with eq | ⟨ge,be,_⟩
  · exact .inl eq
  exact .inr ⟨ge,be,dj_window_parameter_l Z oe le ze num be⟩

end YesMetaZFC.SetTheory.InnerModel
