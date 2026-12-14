import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenProgram
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderReservoirMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaRelation

/-! # 顺从谓词程序的长超幂良基

逐个代表先用相对层内的真值证书在 K 中作分离。附加谓词 P 是 K 的元素，
并非层 X 的元素。由原 j 和全部 K 函数的长良基性直接约束该扩充库存。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P α X c E G f : M.Domain}

variable (k : M.Models KP) in
private set_predicate Dj_amen_cell_d / dj_amen_cell_m (κ X R a i s p) in M using k, k.1 :=
  ⟪∃ x ∈ κ, ∃ y ∈ X, kpair0_sat_l(p,x,y) ∧
    ∃ U ∈ X, ∃ D ∈ X, ∃ S ∈ X, ∃ W ∈ X, Ra_cut_d(R,U,D) ∧ Ra_swc_d(y,U,D,S,W,x,a,i,s)⟫

private theoremₛ dj_amen_cell_delta_l {d} (κ X R a i s p : Term d) :
    (dj_amen_cell_m κ X R a i s p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj
      (ra_cut_delta_l ..) (ra_swc_delta_l ..))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 因 X 自身属于 K，层内有界的真值证书足以在 K 中分离整张代表图。
这里不假设 X 收集全体输出。 -/
theoremₛ Dj_sigma_pool_d.amen_core_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d I c X P E) (amen : Ra_closed_d P X)
    (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) (kx : M.mem κ X)
    (pool : Dj_sigma_pool_d k ω κ c X G) (fg : M.mem f G) : Dj_core_d k ω f := by
  obtain_dep ⟨fn,a,n,F,r,i,b,s,ha,iw,bw,fs,run⟩ := (pool f).mp fg
  obtain ⟨ax,ix,sx⟩ := dj_sigma_slots_l Z hw oa lx kx ha iw bw fs
  have tr := ja_value_trans_l K lx
  let χ : Delta0UnarySchema 6 := {
    code := closedₛ dj_amen_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ dj_amen_cell_delta_l .. }
  let ξ : Env M 6 := ⟨fun j => [κ,X,P,a,i,s].get j,fun _ => κ⟩
  have read p : χ.toUnarySchema.denote ξ p ↔ Dj_amen_cell_d k κ X P a i s p := by
    simp only [χ,schema_read,dj_amen_cell_sat_l k]
    rfl
  obtain_dep ⟨Q,sq⟩ := KP.kprod_exists_l k κ X
  have ct := (cx.transitive_l Z kx).product_l Z hw cx sq
  obtain_dep ⟨g,cg,cut⟩ := ct.sep_l Z hw χ ξ (Fin.cases (cx.transitive_l Z kx)
    (Fin.cases cx (Fin.cases cp (Fin.cases (cx.transitive_l Z ax)
      (Fin.cases (cx.transitive_l Z ix) (Fin.cases (cx.transitive_l Z sx) (fun i => Fin.elim0 i)))))))
  have eq : g = f := by
    apply Z.1.eq_of_same_members
    intro p
    refine ((cut p).trans (and_congr_right fun _ => read p)).trans ⟨?_,?_⟩
    · rintro ⟨_,x,xk,y,yx,tag,U,ux,D,dx,S,tx,W,wx,rs,wit⟩
      have truth := (dj_amen_cert_l Z hw oa lx src amen ha ax (tr _ kx _ xk) iw
        yx (s := s)).mpr ⟨⟨U,ux⟩,⟨D,dx⟩,⟨S,tx⟩,⟨W,wx⟩,rs,wit⟩
      obtain_dep ⟨p',tag',pf⟩ := (run x xk y yx).mpr truth
      exact kpair_unique_l M Z.1 tag' tag ▸ pf
    · intro pf
      obtain_dep ⟨x,xk,y,yx,tag⟩ := fn.1 p pf
      have truth := (run x xk y yx).mp ⟨p,tag,pf⟩
      obtain_dep ⟨U,D,S,W,rs,wit⟩ :=
        (dj_amen_cert_l Z hw oa lx src amen ha ax (tr _ kx _ xk) iw yx).mp truth
      exact ⟨(sq p).mpr ⟨x,xk,y,yx,tag⟩,x,xk,y,yx,tag,U.val,U.property,D.val,D.property,
        S.val,S.property,W.val,W.property,rs,wit⟩
  exact eq ▸ cg

section Collapse
variable {δ j : M.Domain} (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l

/-- 不要求代表属于 X 或整个程序库属于 K。逐一有实际 K 图即可限制长良基关系。 -/
theoremₛ Dj_long_wf_d.program_raw_l (hw : M.IsOmega ω)
    (wf : Dj_long_wf_d l ω κ j δ) (cx : Dj_core_d l ω X)
    (tx : M.TransitiveSet X) (kx : M.mem κ X)
    (core : ∀ f, M.mem f G → Fn0_d κ X f ∧ Dj_core_d l ω f) :
    ∃ T F, Dj_ext_raw_d l κ δ j G T F := by
  obtain_dep ⟨G',stock,_⟩ := dj_core_stock_l C hw (cx.transitive_l z kx) cx
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ U, _rel, read := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using J
  obtainₛ Q, sq := ⟪G' ×ₖ δ⟫
  obtainₛ S, _high, test := ⟪x,y ∈ Q | Dj_ext_edge_d(κ,j,x,y)⟫ using J
  have bq : M.MemberSubset B Q := by
    intro t tb
    obtain_dep ⟨f,fg,x,xd,tag⟩ := (prod t).mp tb
    exact (sq t).mpr ⟨f,(stock.read f).mpr (core f fg),x,xd,tag⟩
  have bound : Wf_rel_d B U := by
    intro T tb ne
    obtain_dep ⟨x,xt,least⟩ := wf cx tx kx stock.read sq test T
      (fun y yt => bq y (tb y yt)) ne
    exact ⟨x,xt,fun y yt yx => least y yt ((test y x).mpr
      ⟨bq y (tb y yt),bq x (tb x xt),((read y x).mp yx).2.2⟩)⟩
  obtain_dep ⟨T,F,col⟩ := wc_map_exists_l z bound
  exact ⟨T,F,B,U,prod,read,col⟩

/-- 原层外的代表不一定属于原层库存；将它们逐项放入 K 库存再限制良基关系。 -/
theoremₛ Dj_long_wf_d.amen_raw_l (hw : M.IsOmega ω)
    (wf : Dj_long_wf_d l ω κ j δ) (oa : M.IsOrdinal α)
    (lx : Ja_value_d R α X) (src : Spred_d J c X P E) (amen : Ra_closed_d P X)
    (cx : Dj_core_d l ω X) (cp : Dj_core_d l ω P) (kx : M.mem κ X)
    (pool : Dj_sigma_pool_d l ω κ c X G) :
    ∃ T F, Dj_ext_raw_d l κ δ j G T F := by
  exact wf.program_raw_l C hw cx (ja_value_trans_l (ZF.models_kpi_l z) lx) kx (fun f fg =>
    ⟨((pool f).mp fg).1,pool.amen_core_l z hw oa lx src amen cx cp kx fg⟩)

end Collapse
end YesMetaZFC.SetTheory.InnerModel

/-! ## 归约层的低域真值

P₀ 是归约谓词，R 才是层的构造谓词。κ 仅须小于带 B 的结构的第一投影；
低码的归还只在 κ 的子集上使用，最后由原始缺口直接供给。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ η a R X L c E P₀ τ₀ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (lx : Ja_value_d R a X) (src : Spred_d I c X P₀ E)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}

include lx in
theoremₛ dj_amen_pure_l {n} {φ : Formula 1 n} (hp : φ.IsDelta0) (cp : φ.FreeClosed) :
    Dj_query_d N (n := n) (fun x =>
      Formula.satisfies (⟨fun i => (x i).val, fun _ => Classical.choice M.nonempty⟩ : Env M n) φ) := by
  refine ⟨n,pr_base_m φ,Sum.inl,.bounded (.pure hp),pr_base_closed_l φ cp,fun x => ?_⟩
  rw [pr_base_sat_l I k src (ja_value_trans_l K lx) _ _ hp]
  exact Formula.closed_env_l φ cp rfl

variable (hw : M.IsOmega ω) (proj : Ra_pr1_d k ω c X τ₀)
  (kp : M.mem κ τ₀) (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L)
include hw lx src proj kp old

theoremₛ Ra_pr1_d.amen_formula_l {n} {φ : Formula 1 (n+1)}
    (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (ξ : Env N n) :
    ∃ D, M.mem D L ∧ M.MemberSubset D κ ∧
      ∀ x : B, M.mem x.val κ → (M.mem x.val D ↔ Formula.satisfies (ξ.push x) φ) := by
  obtain_dep ⟨u,ux⟩ := src.1.2.1
  obtain_dep ⟨a₀,l,F,r,i,b,s,form,iw,bw,fn,run⟩ := pr_s1_query_l Z hw src
    (ja_value_trans_l K lx) (fun _ h => h) ux hp cp ξ (fun j => (ξ.bound j).property)
  obtain_dep ⟨D,dx,read⟩ := proj.separation_l Z kp form bw fn ux iw
  have low : M.MemberSubset D κ := fun x dx => ((read x).mp dx).1
  exact ⟨D,old _ dx low,low,fun x xb => (read x.val).trans ((and_iff_right xb).trans (run x))⟩

variable (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d R η L)
  (inc : M.MemberSubset L X)
include ke le ll inc

theoremₛ Ra_pr1_d.amen_indexed_l
    {t f} (tl : M.mem t L) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f t κ)
    {P : B → Prop} (pred : Dj_query_d N (n := 1) (fun x => P (x 0))) :
    ∃ D, M.mem D L ∧ M.MemberSubset D t ∧
      ∀ x : B, M.mem x.val D ↔ M.mem x.val t ∧ P x := by
  have tr := ja_value_trans_l K lx
  let q := rd_entry0_m (.newest : Term 3) (.bound 1) (.bound 2)
  have d : q.IsDelta0 := rd_entry0_delta_l ..
  have c : q.FreeClosed := by simp -implicitDefEqProofs [q]
  let σ : Fin 3 → Fin 2 ⊕ B := Fin.cases (.inl 0) (Fin.cases (.inl 1)
    (fun _ => .inr ⟨f,inc _ fl⟩))
  have test : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val f) :=
    ((dj_amen_pure_l Z lx src d c).arg_l σ).iff_l fun _ => rd_entry0_sat_l Z.1 ..
  have pre : Dj_query_d N (n := 2) (fun x => P (x 0)) := pred.rename_l (fun _ => 0)
  have via : Dj_query_d N (n := 1) (fun x => ∃ y : B, Rd_entry_d y.val (x 0).val f ∧ P y) :=
    (test.conj_l pre).exists_l
  obtain ⟨n,ψ,ζ,hp,cp,run⟩ := via.unary_l
  obtain_dep ⟨C,cl,ck,testC⟩ := proj.amen_formula_l Z lx src hw kp old hp cp ζ
  have read (i : B) (ik : M.mem i.val κ) := (testC i ik).trans (run i)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => f),fun _ => f⟩
  have law x : φ.denote ρ x ↔ ∃ i, M.mem i C ∧ Rd_entry_d x i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dl,cut⟩ := ja_separation_l Z le.1 ll tl φ ρ (Fin.cases cl (fun _ => fl))
  have sub : M.MemberSubset κ X := tr _ (inc _ (ja_value_ordinals_l K le.1 ll _ ke))
  refine ⟨D,dl,fun x dx => ((cut x).mp dx).1,fun x =>
    (cut x.val).trans ((and_congr Iff.rfl (law x.val)).trans ?_)⟩
  constructor
  · rintro ⟨xt,i,ic,xi⟩
    obtain ⟨y,yi,py⟩ := (read ⟨i,sub _ (ck i ic)⟩ (ck i ic)).mp ic
    have eq : y = x := Subtype.ext (inj.2 _ _ _ yi xi)
    exact ⟨xt,eq ▸ py⟩
  · rintro ⟨xt,px⟩
    obtain_dep ⟨i,ik,xi⟩ := inj.1.2.2 x.val xt
    exact ⟨xt,i,(read ⟨i,sub _ ik⟩ ik).mpr ⟨x,xi,px⟩,xi⟩

theoremₛ Ra_pr1_d.amen_slice_l
    {t f} (tl : M.mem t L) (fl : M.mem f L) (inj : M.IsSetInjectionFromTo I f t κ)
    {n} {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed) (ρ : Env N n) :
    ∃ D, M.mem D L ∧ M.MemberSubset D t ∧ ∀ x : B, M.mem x.val D ↔
      M.mem x.val t ∧ Formula.satisfies (ρ.push x) φ := by
  let σ : Fin (n+1) → Fin 1 ⊕ B := Fin.cases (.inl 0) (fun i => .inr (ρ.bound i))
  refine proj.amen_indexed_l Z lx src hw kp old ke le ll inc tl fl inj
    (P := fun x => Formula.satisfies (ρ.push x) φ) ?_
  exact ⟨n+1,φ,σ,hp,cp,fun _ => Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl)))⟩

theoremₛ Ra_pr1_d.amen_matrix_l (oa : M.IsOrdinal a) (lim : M.IsLimitOrdinal κ)
    {P : B → B → Prop} (p : Dj_query_d N (n := 2) (fun x => P (x 1) (x 0))) :
    ∃ D, M.mem D L ∧ M.IsSetRelationOn I D κ ∧ ∀ x y : B, M.mem x.val κ →
      M.mem y.val κ → (Rd_entry_d x.val y.val D ↔ P x y) := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.binary_l
  obtain ⟨ψ,hψ,cψ,pack⟩ := dj_sigma_pairs_l Z hp cp
  have kl := ja_value_ordinals_l K le.1 ll κ ke
  obtain_dep ⟨Q,f,ql,fl,sq,inj⟩ := ja_square_into_l Z hw le.1 ll lim kl
  obtain_dep ⟨D,dl,sub,test⟩ := proj.amen_slice_l Z lx src hw kp old ke le ll inc ql fl inj hψ cψ ρ
  have tr := ja_value_trans_l K lx
  obtain ⟨rel,yes⟩ := pack src tr (ja_value_closed_l K oa lx).1 ρ sq sub test
  exact ⟨D,dl,rel,fun x y hx hy => (yes x y hx hy).trans (read x y)⟩

end YesMetaZFC.SetTheory.InnerModel

/-! ## 顺从结构上的程序读值

先在临界序数外把代表图延伸为一个统一读式。只有在临界序数以内才使用
代表的存在唯一性。点态公式的自由参数唯一地来自前驱层，不能在层外取值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R P₀ α X c E G f : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X P₀ E) (amen : Ra_closed_d P₀ X) (rx : M.mem R X) (pool : Dj_sigma_pool_d k ω κ c X G)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1

include hw oa lx amen pool in
/-- 由内部程序给出图的同一 Σ₁ 谓词（坐标 0 输入，坐标 1 输出）。 -/
theoremₛ Dj_sigma_pool_d.amen_query_l (fg : M.mem f G) :
    ∃ Q : (Fin 2 → {v // M.mem v X}) → Prop, Dj_query_d N Q ∧
      ∀ x : Fin 2 → {v // M.mem v X}, M.mem (x 0).val κ → (Q x ↔ Rd_entry_d (x 0).val (x 1).val f) := by
  obtain_dep ⟨ρ,read⟩ := ((pool f).mp fg).2.amen_read_l Z hw oa lx src amen
  refine ⟨fun x => Formula.satisfies ((ρ.push (x 0)).push (x 1)) pr_swt_m,?_,
    fun x h => (read (x 0) (x 1) h).symm⟩
  let σ : Fin 5 → Fin 2 ⊕ {v // M.mem v X} :=
    Fin.cases (.inl 1) (Fin.cases (.inl 0) (fun j => .inr (ρ.bound j)))
  refine ⟨5,pr_swt_m,σ,pr_swt_sigma1_l,pr_swt_closed_l,fun _ =>
    Formula.closed_env_l _ pr_swt_closed_l ?_⟩
  exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))

include hw oa lx amen pool in
/-- 将一组代表在指定坐标的取值同时代入同一查询；坐标可重复。 -/
theoremₛ Dj_sigma_pool_d.amen_values_l {n m : Nat} (h : Fin n → M.Domain) (hg : ∀ j, M.mem (h j) G)
    (a : Fin n → Fin m) {P : (Fin m → {v // M.mem v X}) → (Fin n → {v // M.mem v X}) → Prop}
    (p : Dj_query_d N (n := m+n) (fun x =>
      P (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd m j)))) :
    ∃ Q : (Fin m → {v // M.mem v X}) → Prop, Dj_query_d N Q ∧
      ∀ x : Fin m → {v // M.mem v X}, (∀ j, M.mem (x (a j)).val κ) →
        (Q x ↔ ∃ y : Fin n → {v // M.mem v X}, (∀ j, Rd_entry_d (x (a j)).val (y j).val (h j)) ∧ P x y) := by
  have pull j := pool.amen_query_l Z hw oa lx src amen (hg j)
  let t j := Classical.choose (pull j)
  have cert j := Classical.choose_spec (pull j)
  let arg (x : Fin m → {v // M.mem v X}) (y : Fin n → {v // M.mem v X}) j : Fin 2 → {v // M.mem v X} :=
    Fin.cases (x (a j)) (fun _ => y j)
  let W := fun x y => (∀ j, t j (arg x y j)) ∧ P x y
  refine ⟨fun x => ∃ y, W x y,Dj_query_d.rows_l (N := N) (m := m) (n := n) (P := W) ?_,fun x hx => ?_⟩
  · refine Dj_query_d.conj_l (Dj_query_d.all_l fun j => ?_) p
    let b : Fin 2 → Fin (m+n) := Fin.cases (Fin.castAdd n (a j)) (fun _ => Fin.natAdd m j)
    refine ((cert j).1.rename_l b).iff_l fun x => ?_
    exact Iff.of_eq (congrArg (t j) (funext (Fin.cases rfl (fun _ => rfl))))
  · exact exists_congr fun y => and_congr (forall_congr' fun j => (cert j).2 (arg x y j) (hx j)) Iff.rfl

include hw oa lx amen rx pool in
/-- 选择一份真代表，值满足所给查询。 -/
theoremₛ Dj_sigma_pool_d.amen_witness_l (sub : M.MemberSubset κ X)
    {P : {v // M.mem v X} → {v // M.mem v X} → Prop}
    (p : Dj_query_d N (n := 2) (fun x => P (x 1) (x 0)))
    (all : ∀ x : {v // M.mem v X}, M.mem x.val κ → ∃ y, P x y) :
    ∃ g, M.mem g G ∧ ∀ x y : {v // M.mem v X}, Rd_entry_d x.val y.val g → P x y := by
  obtain ⟨d,φ,ρ,hp,cp,read⟩ := p.binary_l
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_select_l Z hw oa lx src amen rx sub hp cp ρ (fun x h => by
    obtain_dep ⟨y,yes⟩ := all x h
    exact ⟨y,(read x y).mpr yes⟩)
  exact ⟨g,gg,fun x y h => (read x y).mp (sel x y h)⟩

end YesMetaZFC.SetTheory.InnerModel
