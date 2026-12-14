import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowCeilingCut
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowDelegate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowSelfName

/-! # 主码表示的相对容纳传递

若高逆层已有容器，原容器可直接继续用。否则高图为同谓词自图；
低名反读给出参数原像仍生成高层，藉指定的规范性固定该参数。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)
local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1

include r in
theoremₛ Dj_names_d.window_graft_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (amen : Ra_closed_d P H) (ph : M.mem p H)
    (h : Ra_r1_d k ω A β l H θ p α Y V d S)
    (vm : Ra_closed_d V Y) (lim : M.IsLimitOrdinal θ)
    (relative : ∀ t, M.mem t Y → ∀ z, M.mem z H → M.MemberSubset z t → M.mem z Y)
    (native : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val G))
    {φ : Formula 1 3} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (good : ∀ x : N.Domain, M.mem x.val D →
      (Finite_d I ω x.val ∧ M.MemberSubset x.val θ) ∧
        ∀ y : J.Domain, Rd_entry_d x.val y.val G ↔
          Dj_read_name_d J φ ⟨p,ph⟩ ⟨x.val,h.initial _ x.property⟩ y)
    (old : Dj_window_solid_d k ω A H P)
    (fixed : ∀ {g b}, Spred_s1map_d I l C l C g hi.1 hi.1 → Rd_entry_d A A g →
      Rd_entry_d b p g → Ra_r1_gen_d k ω l H θ b → b = p) :
    Dj_window_solid_d k ω A Y V := by
  obtain_dep ⟨t,mark⟩ := old.accept_l Z hi
  obtain_dep ⟨v,vy,lift⟩ :=
    r.window_delegate_l Z h.index.1 h.level hw ob lh amen native mark.1 ph h
  refine ⟨d,S,v,lo,dj_window_receipt_l Z
    (fun X B U => B = A → Dj_window_resident_d A Y V X U)
    hw h.index.1 h.level lo vy ?_⟩
  intro γ X B c U R j og lx sx f hit ba eq
  subst B
  obtain_dep ⟨δ,F,Q,b,L,g,od,lf,_,agree,top,xf,⟨q,qp⟩,image,inside,_,sm,m⟩ :=
    lift og lx sx f hit ba
  have aa := agree _ _ ba
  have cap := dj_window_recover_l Z (fun X B U => B = A → Dj_window_resident_d A H P X U)
    hw ob lh hi amen mark sm m (ja_value_trans_l K lf) top aa rfl
  rcases cap with ⟨eqF,eqQ⟩ | ⟨a,W,oa,lw,fw,qw,prior⟩
  · subst F
    subst Q
    obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sm hi
    have xy := dj_window_compare_l Z og lx h.index.1 h.level sx lo f ba
    have gen := r.window_self_name_l Z hw (ja_value_trans_l K h.level)
      (ja_value_trans_l K lh) h.initial h.height lim ph hp cp good sx
      (ja_value_trans_l K lx) xy (f.s0_l I) m agree image qp
    have key := fixed m aa qp gen
    subst q
    exact h.code.window_from_self_l Z hw ob lh hi amen h.index.1 h.level h.initial
      h.height vm og lx xy sx lo (f.s0_l I) m agree qp
  have xw : M.mem X W := by
    rcases dj_window_segment_l Z og lx od lf xf with eq | mem
    · exact eq.symm ▸ fw
    · exact ja_value_trans_l K lw F fw X mem
  exact .inr ⟨a,W,oa,lw,xw,inside oa lw fw qw xw,fun t ty z zw sub =>
    relative t ty z (prior t (h.initial t ty) z zw sub) sub⟩


end YesMetaZFC.SetTheory.InnerModel
