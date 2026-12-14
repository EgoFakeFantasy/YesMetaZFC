import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverBandPair

/-! # 同一外部低表同时分解到两张旧索引表

支撑的放大在 Jη[A] 中完成；不要求 κ 到原支撑的索引属于 Jη[A]。
特别地，这里没有把 E 的所有小单射假定为 Jη[A] 的元素。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ Dj_frame_d.band_join_l (fr : Dj_frame_d k κ E δ F j)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal η) (lx : Ja_value_d A η X)
    (ht : Ra_height_d η X) (xe : M.MemberSubset X E) (kn : ∃ i, M.mem i κ)
    (se : M.mem s η) (te : M.mem t η) (fe : M.mem f E) (ge : M.mem g E)
    (ff : Fn0_d κ s f) (fg : Fn0_d κ t g) :
    ∃ w b p q, M.mem w η ∧ M.mem b E ∧ M.mem p X ∧ M.mem q X ∧
      Fn0_d κ w b ∧ Fn0_d w s p ∧ Fn0_d w t q ∧
      Cp0_d κ w s b p f ∧ Cp0_d κ w t b q g := by
  obtain_dep ⟨i,ik⟩ := kn
  obtain_dep ⟨a,as',_⟩ := ff.2.1 i ik
  obtain_dep ⟨z,zt,_⟩ := fg.2.1 i ik
  obtain_dep ⟨w,p,q,we,px,qx,fp,fq,onto⟩ :=
    dj_band_pair_l Z hw lim lx ht se te ⟨a,as'⟩ ⟨z,zt⟩
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 6))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 7))
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 8))
            (rd_entry0_m (.bound 3) .newest (.bound 9))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 6 :=
    ⟨Fin.cases s (Fin.cases t (Fin.cases f (Fin.cases g (Fin.cases p (fun _ => q))))), fun _ => q⟩
  have read v l : φ.denote ρ v l ↔ ∃ x, M.mem x s ∧ ∃ y, M.mem y t ∧
      Rd_entry_d l x f ∧ Rd_entry_d l y g ∧ Rd_entry_d v x p ∧ Rd_entry_d v y q := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have sub := ja_value_ordinals_l K lim.1 lx
  have pars : ∀ l, M.mem (ρ.bound l) E :=
    Fin.cases (xe s (sub s se)) (Fin.cases (xe t (sub t te))
      (Fin.cases fe (Fin.cases ge (Fin.cases (xe p px) (fun _ => xe q qx)))))
  obtain_dep ⟨b,be,fb,sel⟩ := fr.band_select_l Z lim.1 lx xe
      (fr.inject.1.input_mem_of_pairMember fr.move) (sub w we) φ ρ pars (by
    intro l lk
    obtain_dep ⟨x,xs,lx'⟩ := ff.2.1 l lk
    obtain_dep ⟨y,yt,ly⟩ := fg.2.1 l lk
    obtain_dep ⟨v,vw,vx,vy⟩ := onto x xs y yt
    exact ⟨v,vw,(read v l).mpr ⟨x,xs,y,yt,lx',ly,vx,vy⟩⟩)
  refine ⟨w,b,p,q,we,be,px,qx,fb,fp,fq,⟨ff,fun l lk => ?_⟩,fg,fun l lk => ?_⟩
  · obtain_dep ⟨v,vw,lv⟩ := fb.2.1 l lk
    obtain_dep ⟨x,xs,_,_,xl,_,vx,_⟩ := (read v l).mp (sel l v lv)
    exact ⟨v,vw,x,xs,lv,vx,xl⟩
  · obtain_dep ⟨v,vw,lv⟩ := fb.2.1 l lk
    obtain_dep ⟨_,_,y,yt,_,yl,_,vy⟩ := (read v l).mp (sel l v lv)
    exact ⟨v,vw,y,yt,lv,vy,yl⟩

end YesMetaZFC.SetTheory.InnerModel
