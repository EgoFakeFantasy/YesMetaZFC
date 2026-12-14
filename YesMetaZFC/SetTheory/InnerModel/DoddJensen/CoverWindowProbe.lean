import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowParameter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCut
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveProbePass
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenRecord

/-! # 缺失截面的同步压缩

B 和 β 的内部号表装入同一个传递载体，故由同一个 ζ 方块关系恢复。
只压缩见证，不把任意 β<η 当成 ζ 的子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ Ja_member_d.window_image_l
    (hz : Ja_member_d Q ζ) (hf : Ja_member_d Q f) (hd : Ja_member_d Q D) :
    ∃ W, Ja_member_d Q W ∧ M.MemberSubset W ζ ∧
      ∀ i, M.mem i W ↔ M.mem i ζ ∧ ∃ x, M.mem x D ∧ Rd_entry_d x i f := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => f),fun _ => D⟩
  have read i : φ.denote ρ i ↔ ∃ x, M.mem x D ∧ Rd_entry_d x i f := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨W,hw,rows⟩ := ja_member_separation_l Z hz φ ρ (Fin.cases hd (fun _ => hf))
  exact ⟨W,hw,fun i iw => ((rows i).mp iw).1,fun i => (rows i).trans (and_congr Iff.rfl (read i))⟩

theoremₛ dj_window_inverse_l (le : Dj_window_domain_d A η E)
    (be : M.mem β E) (fe : M.mem f E) (inj : M.IsSetInjectionFromTo I f β ζ)
    (sub : M.MemberSubset D β) (we : M.mem W E)
    (rows : ∀ i, M.mem i W ↔ M.mem i ζ ∧ ∃ x, M.mem x D ∧ Rd_entry_d x i f) :
    M.mem D E := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => f),fun _ => W⟩
  have read x : φ.denote ρ x ↔ ∃ i, M.mem i W ∧ Rd_entry_d x i f := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T,te,spec⟩ := le.sep be φ ρ (Fin.cases we (fun _ => fe))
  have eq : T = D := by
    apply Z.1.eq_of_same_members
    intro x
    rw [spec x,read x]
    constructor
    · rintro ⟨_,i,iw,xi⟩
      obtain_dep ⟨_,y,yd,yi⟩ := (rows i).mp iw
      exact (inj.2 y x i yi xi) ▸ yd
    intro xd
    obtain_dep ⟨i,iz,xi⟩ := inj.1.2.2 x (sub x xd)
    exact ⟨sub x xd,i,(rows i).mpr ⟨iz,x,xd,xi⟩,xi⟩
  exact eq ▸ te

theoremₛ dj_window_encode_l (oe : M.IsOrdinal η) (le : Dj_window_domain_d A η E)
    (ze : M.mem ζ η)
    (num : ∀ x, M.mem x E → ∃ g, M.mem g E ∧ M.IsSetInjectionFromTo I g x ζ)
    (be : M.mem B E) (bd : M.mem β η) (sub : M.MemberSubset D β)
    (hd : Ja_member_d B D) (miss : ¬ M.mem D E) :
    ∃ Q W, M.mem Q E ∧ M.IsSetRelationOn I Q ζ ∧ Ja_member_d Q B ∧
      Ja_member_d Q D ∧ Ja_member_d Q W ∧ M.MemberSubset W ζ ∧ ¬ M.mem W E := by
  have he := le.low β bd
  obtain_dep ⟨f,fe,inj⟩ := num β he
  obtain_dep ⟨G,ge,pair⟩ := (le.closed).1.exists_l k .pair be fe be
  obtain_dep ⟨Q,qe,rel,hg,_⟩ := dj_window_parameter_l Z oe le ze num ge
  have hb := hg.transitive_l Z ((pair B).mpr (.inl rfl))
  have hf := hg.transitive_l Z ((pair f).mpr (.inr rfl))
  have hqd : Ja_member_d Q D := by
    let N := ja_model_l Z Q
    have im := (ja_class_l Z Q).inner_l
    obtain_dep ⟨b,L,ob,ll,dl⟩ := hd
    let t : N.Domain := ⟨b,ja_member_ordinal_l Z Q ob⟩
    let p : N.Domain := ⟨B,hb⟩
    obtain_dep ⟨U,lu⟩ := ja_value_exists_l (ZF.models_kpi_l (ja_model_zf_l Z Q)) p t
    have raw : Ja_value_d B b U.val := Ja_value_d.image_l (M := N) (N := M)
      Subtype.val im.inj im.full (A := p) (a := t) (Y := U) lu
    exact U.property.transitive_l Z ((ja_value_unique_l K ll raw) ▸ dl)
  obtain_dep ⟨W,hw,ws,rows⟩ := Ja_member_d.window_image_l Z (ja_member_ordinal_l Z Q (oe.mem ze)) hf hqd
  exact ⟨Q,W,qe,rel,hb,hqd,hw,ws,fun we => miss (dj_window_inverse_l Z le he fe inj sub we rows)⟩

end YesMetaZFC.SetTheory.InnerModel

/-! # 读回顺从谓词上任意内码的缺失迹

高端用原内部 Σ₁ 程序取四个实参；低端只读实际的四证书关系，
不另假定逆像语法码合法。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β z t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ dj_window_probe_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d B α X) (src : Spred_d I c X U V) (amen : Ra_closed_d U X)
    (sub : M.MemberSubset β X) (query : Ra_s1_subset_d I ω c X β z) :
    ∃ u a i s, M.mem u X ∧ M.mem a X ∧ M.mem i X ∧ M.mem s X ∧
      ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s := by
  obtain_dep ⟨a,n,F,r,b,s,u,i,ha,bw,fs,ux,iw,read⟩ := query
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx ux ha iw bw fs
  refine ⟨u,a,i,s,ux,ax,ix,sx,?_⟩
  intro x
  rw [read x]
  refine and_congr_right fun xb => ?_
  rw [dj_amen_cert_l Z hw oa lx src amen ha ax ux iw (sub x xb)]
  constructor
  · rintro ⟨B,D,S,W,h⟩
    exact ⟨B.val,B.property,D.val,D.property,S.val,S.property,W.val,W.property,h⟩
  rintro ⟨B,bx,D,dx,S,sx,W,wx,h⟩
  exact ⟨⟨B,bx⟩,⟨D,dx⟩,⟨S,sx⟩,⟨W,wx⟩,h⟩

theoremₛ dj_window_inside_l
    (oa : M.IsOrdinal α) (ly : Ja_value_d B α Y)
    (hx : M.mem X Y) (hu : M.mem U Y)
    (hb : M.mem β Y) (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (probe : ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s) :
    M.mem z Y := by
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
        (.conj (ra_cut_m (.bound 6) (.bound 3) (.bound 2))
          (ra_swc_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
            (.bound 7) (.bound 8) (.bound 9) (.bound 10))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..))))) }
  let ρ : Env M 6 :=
    ⟨Fin.cases X (Fin.cases U (Fin.cases u (Fin.cases a (Fin.cases i (fun _ => s))))),fun _ => X⟩
  have test x : φ.denote ρ x ↔ Dj_cut_probe_d k X U x u a i s := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      ra_cut_sat_l,ra_swc_sat_l k]
    rfl
  have sub := (ja_value_trans_l K ly) X hx
  obtain_dep ⟨D,hd,spec⟩ := ja_separation_l Z oa ly hb φ ρ
    (Fin.cases hx (Fin.cases hu (Fin.cases (sub u ux)
      (Fin.cases (sub a ax) (Fin.cases (sub i ix) (fun _ => sub s sx))))))
  have eq : D = z := by
    apply Z.1.eq_of_same_members
    intro x
    rw [spec x,probe x,test x]
  exact eq ▸ hd

theoremₛ Ja_member_d.window_probe_l
    (hx : Ja_member_d B X) (hu : Ja_member_d B U)
    (hb : Ja_member_d B β) (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (probe : ∀ x, M.mem x z ↔ M.mem x β ∧ Dj_cut_probe_d k X U x u a i s) :
    Ja_member_d B z := by
  let f : Fin 3 → M.Domain := Fin.cases X (Fin.cases U (fun _ => β))
  obtain_dep ⟨α,Y,oa,ly,all⟩ :=
    ja_member_finite_l Z f (Fin.cases hx (Fin.cases hu (fun _ => hb)))
  exact ⟨α,Y,oa,ly,dj_window_inside_l Z oa ly (all 0) (all 1) (all 2) ux ax ix sx probe⟩

end YesMetaZFC.SetTheory.InnerModel
