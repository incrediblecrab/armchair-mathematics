```python
from pathlib import Path
import base64, zlib, tempfile, subprocess
import networkx as nx

caps85=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
header85=r"""c-oy;+iu&s5`FhqC^%>!MRID{Nt>9ag9ZimLxCbdvHK$M1iGb`FOncijvUATzSoeHW4q}F&H-$Z9FcRMHDd2SSspK&B()|{R?CmFPGZ-+oK1U;%<^AW9<EYZhH+})4Ku`_e4WO1QBAVEo-$4Qn>SdEhL1Jt#YHY_3rp*P`#0V<JZ^5UKizocb0GNE_dpyCue|G<(a`e;SGS)(d1lMbtHQ)=@`m1M$9lx)OYk7PdwP7ON0tOvf__8c$!DUh!aBuBgnUJWqDnC6)5|9ChXWCiJmD?ZdIb&4`!cOoHch0bmd>_H>!!--U?~FmK^=5)kX9enitT#F31yfmPte)v)LN!>omSHORggZU!cVIygKvTn@8=pbPo`;3V_LG_y2ujvDywa0+fz<^;RDvQo{CE86k-)lu2|^0PDhJCi$IG&%bx7;j7Lt-+8;@{9dbT;eU0#RSTf;0OR#nOC3q1$WcM^g>?;ikgEK=BL?TE8e{o$HW`$CwRc*g;{@@&_QbTM#d0;j1f;_ms798jAF^b@edVZxRJJ6=VsRpMStt{>0{61*J`T4z?e^GNf=YGYsZ?=q_zI|_Iu)t9vu0??OVy7#3^Cu~!o27k6th|;JA1_vtyp0mhpi0a6#zC^yS>B|?Y|m{5ZZkM|cHr~{XbaF5odgRkW}LULuZ!OpDe+0G1L3$NiiV9IW;A%ohTHKG-RxSZuyrDm)=f5j{jRTfPW@A9Pc}&!Y92$)ai}E?vHkUxB>nz+p<n;bO+_PV`&xe^o%m3Mls@sl>4W4)q#ALVuF56Q<1q^3g^f&UMKD9AwW@|UB3NLt5!zTJ9{qQ32{%XL&L`Jweh`KXVaO(PmVst!?L>+<Cw^g7g&S3u*Hf$H+kplY?`o$CajA+dDYgeWGzSghP~J)+s(&ehx#0HvgMZ^(0KLj!AcSkrKl(RsBwv$&Cx$RQE&$CIuQk{8J6uN{SF^s-99(yaVfQ@CmZ_bmZT(14)zo2~6}eqrM(M9Cw;iv%O!LHcoWo+3kSZtNm^A4M43grqY~)P4Njksls6D+epPI{$P-iYaJg5L6FU}}2oUN`0%~EDBsqL`i_$*X>PGzcfkO^0DbqH!KD_zReGQe=gM;a9{ae$Q)h0eOP*!5&xH8HwMRXo8X+n?52#c~C_f>iVh^TvvcRavD{+So$&$O3S--ur8<{pAHhL#%@RXb<}k9Eu5^5n!I&<hnrWj`xp4Cy&>JX$sFJluk?Ky&sqBKYF?uD=+MiHRhOEV9tJAl0_Pd@mtmY?d|BZRpq~I|MS529VTbZ(-U%n1a(HyT$_cB4l}ku+r8iZN^{d<axaep^uO)SD}!s{C6ZQ#g4UT<W}c^^ng(js$TZQjxLE2PFpa{{vs52To}^9!<p!9Tah|)^Zz&~J+5Jo28QdoRC2~Y~k(%f399r_TGh68}66ZE7P&;1z$%H13flTRgm0lMIjct!F)@iiNg4})*vz_*!Nk64m%e8N^qxz0vLyX1{>jr03jK#Tf9uO~vZpt{aq!m17X2*XybZ?pRnv1X=llO4gWnPtriLE_LS<m7upHA^xF^v$beqWbn=tcTvIGsiejta#q@l^9j&qLN(g~sN6r!XBF)xxNDlCxGD_4pVy*%Ao<SQcemG<i+_Z-qk*WLpBqdCL?<F}HJf;m{f*wQ6P0&U{v&>0BR`gocdo3Nnrp<GV@>WM`%!6X`U+8;nVICZ^N*x$oTh<J;RKcDhl2SB?6A7O_Gtbqh~V7HD{qI@Me^DmuH)OeVi4V4v+#Dr?^NJsB5Oipe{vuf?mh0Z(nxK_!rs_w2#}wS9r@NO<TsCq+5;@BG1F{I(w6jSiQiyU*i+sS|#6A>H=_OO{flOqJ%&Rv9v9+7794TRpmZ;IxB5C7oxqIJEV!ME+nubfjbC<q4-t0IEh6kfz2uvF2SlDoCcn8SJ5M5Bj*OjK`~Do!V;!3TPc~twGjlY3mz`A)Q-4R0CL&-@~RZtN`B-f}5`kv}>lM{j`dvJ_3J0?!FvNv&_&ez2>cPdQm9hvVMJ`UiO;{^`c81EpF{Si*fhO^p-v|PKVvKKI%T3qaB3J4k2u&APfo~fY?lTSPde7b`lPeo2X6T!y>lmB6ssh7dX1L=nKlS0Q8)AO*-2>T8t%J(XBSr;(!fcutDw9Rf%}SON8_PWP<MAi;7}t$tF5w5qc+tNZq7xFH(JU8mYlC4tNUjy}^1XWr!Q$z6U8e#e$=0rtD3*@KW{qGbp4kj4i%15iD%fEF-}4g6*)SSaiY^i$nJt>AT)P?0D82"""
unpack=lambda s:zlib.decompress(base64.b85decode(s))
caps=[nx.from_graph6_bytes(s) for s in unpack(caps85).splitlines()]
data="".join(f"{len(g)} {g.number_of_edges()} "+" ".join(f"{a} {b}" for a,b in g.edges())+"\n" for g in caps)
main=r'''
// Meet reachable profiles to obtain stronger, synthetic obligations.
// A failed synthetic obligation is NOT a failed graph closure.
using Bits=vector<uint64_t>;
vector<Bits> accepts;
void mates(int s,int j,int h,Bits &b){
 if(j==5){b[h/64]|=1ull<<(h%64);return;}
 int t=s%P;for(int u=0;u<nm[t];u++)mates(s/P,j+1,h+pw[j]*mate[t][u],b);
}
int misses(const Profile &s){
 int n=0;
 for(auto &b:accepts)for(int p=0;p<120;p++){
  bool yes=false;
  for(int x:s.v){int h=perm(x,p);if(b[h>>6]>>(h&63)&1){yes=true;break;}}
  n+=!yes;
 }
 return n;
}
V dense(const Profile& S){
 ++ep;V r;for(int s:S.v)for(int x:up[s])if(seen[x]!=ep){seen[x]=ep;r.push_back(x);}
 assert((int)r.size()==S.mass);return r;
}
int main(){
 init();vector<Profile> caps,kids;
 for(int i=0;i<104;i++){
  caps.push_back(Gen().read());Bits b((K+63)/64);
  for(int s:caps.back().v)mates(s,0,0,b);
  accepts.push_back(move(b));
 }
 vector<V> align(10);
 for(int p=0;p<120;p++){
  int i=0,j=0;while(perm(1,p)!=pw[i])++i;while(perm(18,p)!=pw[j])++j;
  if(i>j)swap(i,j);align[find(letters.begin(),letters.end(),make_pair(i,j))-letters.begin()].push_back(p);
 }
 for(auto &s:caps)for(int l=0;l<10;l++)kids.push_back(step(s,l));
 int bad=0;for(auto&s:kids)bad+=misses(s);
 cout<<"Exact one-letter family: "<<kids.size()*12480<<" closures; failures "<<bad<<endl;
 V by(kids.size());iota(by.begin(),by.end(),0);
 stable_sort(by.begin(),by.end(),[&](int a,int b){return kids[a].mass<kids[b].mass;});
 // Anchor 0,1 to the most recent pair. The other three rails are free.
 // Maximize intersection of up-sets over the twelve allowed alignments.
 auto meet=[&](V &S,const Profile &target,const V &ps){
  load(target);int best=-1,k=-1;
  for(int p:ps){
   int v=0;for(int x:S)v+=in[perm(x,p)];
   if(v>best){best=v;k=p;}
   if(v==(int)S.size())break;
  }
  S.erase(remove_if(S.begin(),S.end(),[&](int x){return !in[perm(x,k)];}),S.end());
  clear(target);return k;
 };
 V all(120);iota(all.begin(),all.end(),0);
 for(int mode=0;mode<3;mode++){
  V S;int fst=by[0],p0=align[fst%10].front();
  load(kids[fst]);for(int x=0;x<K;x++)if(in[perm(x,p0)])S.push_back(x);clear(kids[fst]);
  V seq=by;
  if(mode==1)reverse(seq.begin(),seq.end());
  if(mode==2){mt19937 rnd(106);shuffle(seq.begin(),seq.end(),rnd);}
  int count=0;
  for(int k:seq){
   meet(S,kids[k],align[k%10]);++count;
   if(!S.size())break;
  }
  auto C=compress(S);
  cout<<"greedy alignment "<<mode<<" input profiles "<<count<<" guaranteed mass "<<C.mass
      <<" minimal signatures "<<C.v.size()<<" missing cap closures "<<misses(C)<<endl;
  for(int round=1;round<=15&&C.mass;round++){
   int old=C.mass;
   // Descending iteration: if no shrinkage, each of ten successors
   // contains a port permutation of this very same common kernel.
   for(int l=0;l<10;l++){
    auto t=step(C,l);meet(S,t,all);
   }
   C=compress(S);int m=misses(C);
   cout<<"  round "<<round<<" mass "<<C.mass<<" minimal "<<C.v.size()<<" missing "<<m<<endl;
   if(C.mass==old){cout<<"  post-fixed; all-word proof? "<<(m==0)<<endl;break;}
   if(m==12480)break;
  }
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c"
    s.write_bytes(unpack(header85)+main.encode())
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
