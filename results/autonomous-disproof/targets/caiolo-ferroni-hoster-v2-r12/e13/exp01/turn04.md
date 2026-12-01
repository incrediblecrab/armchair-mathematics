```python
import base64, zlib, tempfile, subprocess, shutil, itertools, math, time
from pathlib import Path
from collections import Counter
import sympy as sp

packed = r"""c-o~H+iv1Y@;zVSIje)ZLx;hT%p{m5Z=;dUInur)`+%ItH{u50gbkPh&bMz>b=#QCWLK-5i`}lOuC9AkbM+6E1<59itf`m0<!e>N>FlZlT(7--7Z7-58Lg`eP+5g4y8x-Ytk#it!7BBN?&l`U*I~4d!q<0*Z4^}bdUmxbRrY3OUK*8!7ep4E;uzqQ+`xffZeObg@+|eXDGJg6zcs)o00F`Z{bX)Wr}n)oigmN9^1@e@`Estdxe6_nsfzK#m9@y%40qPjcIqi3BJR}vJ|Zo|B(m-eYx@rVh*+|EHnVvHaDWEStX&x&8B1Pb4h*<swl1YP8}Mvw-@Ly18<kWldkvBwtmgdlNCXl%veEUDc7fDD8%SwC))RP*9$EdOPv8^%2C~!DiPTLu2?_5Bd~W$+9aWokW_eN$ABPhU*=+GOdc?h3cd~ua3+HqN4%`Hl^+&Y-?v*iUTdE(?Yh~p{wD!QLjI(De$g{HQZ8^QsB2QK<w*w?)yl;>1oYsJoEeG?&FKm;Q>Me^xUh`|)et5XM9o|2D9e)|$*<T;-zl@*${L?Xl0(Cr_jmcu5ly)LU8?bK<FT}Iei_jgU>iof--@5W}68?F)l0&EC%Sq9CZ%-I&7po)!izE2GYu>rQQVZtIm+stl`JsN1v<_Tn{~~>}JRw<>lo7Ebep^Yd6FZ4cAqU!%yPH7lUofbE`-*eT-!k0g)}htNmBuObIR-@IB_j6?`Ofh><U3b?0{QO60EoQbUpYSH=88U1RQwN0eFF7$a<e^mqCv4K<5%AcRt!YnyByVme`O8?(ZG-1RK~c722mC=5Z$;8*q*K+qo?06=w_&Vv<7cOV(DD`HnSF`_N2zKZ`J}0?`^8wQk86W3>FGFFVH9;ovJ>aG5SbzqN;9YWdy+xIyweaC>N!PLFc?DEfOdrY#~(09UwUCm*!i5pLI~7V=~BBS)NkRWRycoin9e<&a&qCp*huq3eiNEg0-5;rK6xwc+$IO*^TPk{IhC~@R}1g87c>h6&;Y`0cGV?DzMOsg{P>dkukMJ(<sdyW3E-Sm#MdkUXhNiM9Lk4$6!aK(>4SuFvNnzXhZ^E7%;xDAb0~KGWBXU6ssGX3rfF6wGvb-r?}*c#>OR<L!C9lcQ#m&3E=D!Qb+-}p3M)7dFftDZQJx_Dbx+5)>10x1o35rLNVtcxNE$AcG6W_oBrulF`b)=jo3P;HpUP!vkG{Yb9?CGe^c0ZUb5=cM4z5Y`&K)Eo*P{;MVDVM-&E)wcy(guKxd!2CaOV`dMZ6?6Af?=(XgLN-`N9@Vu;lc(Z}QdlU(v%55GM6@;Ts1PEYuv7JHE%sYcZOJs6OS%@MlHu-B`n-Xp;QIvH}YJ+eK*_fwzXdjm(gn{X@EdALZtxAG?=Y?>x<5r5SGDFAQZg<l6jVR%4k(G>r81k(OqA+`TJcka8mx4;yx_OPop&anMk@N?)gukWLwj7x}J1vP&$uLh~xhvG2bxUk;1*Rb5;l4|My5P5%j<?8SRIX@IW#Jr#9N!u8uWQaEHDL1|G+<NnY*X#NC_95V%mgV=u&mEQ+)t4;lf%j40d|~y#2juN=_|?9>w;#r%vHfs=dw&N=PN!*(x#2A6wQnYa1Mq&?4?F>E;O(EzbHKk~T00PRB4SK61Xx}eGFsGvUL8(3$dZWtAmM`6F|1>b94{un=`)6vFk^-eFP*O#j^|KaiKgMVy*`zze$><;N~x#`k>hbSm7^xSsK!!pJa-xGWmku1M8Vm_CW8NShrz+%!R?f~VO#1DrCbSNs4hm1s2w@VPLafdxrCidT_jmEXz<>cmq&@rmejXD*Z@^^2^Ce-$&$t-(*w0d5HoZ?Nz98ChpcF%s9;bK3wU(7$G|<Fj-1%cw?^Lhk+GJ+i)P6u`t4Nn*p=tWwaAMg-((dl^)&NrMUiu123+hQan#3lFlrrkM|o)znv@iG`h92?K)B;kcTm}JJ$vaHr8A_oQ_2FR)lr3l1BS$;5h#@B>WHcdxD=p`hWLPK53P$+osKjecQD9t*w~G*X7GEqieKtibOhF;AL!;31C`P2RcKMgFGeh2Y6i4)D(%rdK`1A^B$0=7CcoT1{{6&;e8QfX4c1D*V*-c)KAfZyH(e4y|NU~yf$D_3OuNHWo>@D1mPSH`g8)cynYws1W$$0#XHdh->Z3@dSfT<E9OxkHGIdf)o%6K(L$U(0=<Ims$?~O<Sp5zX>sc0z{sZEKsVOKJ43dF2!Kcq5bvhKImLevKxI=MjMGNHtP*|*hhX}A(i6E3%;sOzx*&ioC*?8?2nq(bKi0h6RkS#$Y5g5tIYt<UMW&%?8{$@Lr{<uR4xj>+AfIb0zergq})<AiLr_cL+H2b_-yDfIvw;@pv`oyfS@M54pM%VOtArI)K*W+IxgV5wtb4&POB7Ixun*xgu#C#bgkW@_|P_;E>JFC|F35u)DqucUY5**6#T8ED=Ignews3}Q8y7T@=DF5uGN(6AH3!57oa>R~ss3a~OLh7`wM8)4<*+7dykVGEzU<Zmvvm_kq^#ns6isIBx-IF+g;f~IYY2LZZS3f|yn!7*m_dnkM<+lGZ3s6E|g0;0_=+|YT0?!-OOc`qmoQ`wtsQJMd=LEx$Hh<gQh_0EVR%VJiyR!E-(LB!Wp^|Ufd-|z4w=lz4Z{FhQMR*qydIv=3bKm6=T`;!oB@T0H0U_C!yX!5yp^lS;6-s#Qz?(?Lstp&APCfcB7nkwq-On#27olY5`UiCg+u!GLV{E*|{2od<#I91hpJnKnHuBTlNL_isn&Cp9KDF<M@Q1e}hq<6ebU|&$(eq_A^{^e#@PofjIRpbj{o_TTve}HTkJx!w3Vow(KRx`(g9vKcwQAz05D^!uiI$bn!2%goLAQ5Iq)xzVDs;I9|7QI*oz{;2fX0-VADsRT(&S--"""
cpp = zlib.decompress(base64.b85decode(packed)).decode().split("int main(){")[0]
cpp = cpp.replace("vector<F> fs;", "vector<const F*> storage;\n#define fs_ref(i) (*storage[i])")
cpp = cpp.replace("int id=fs.size();interned.emplace(f,id);fs.push_back(move(f));return id;",
                  "int id=storage.size();auto t=interned.emplace(move(f),id);storage.push_back(&t.first->first);return id;")
for s in ('u','v','child'):
    cpp=cpp.replace('fs['+s+']','fs_ref('+s+')')
cpp += r'''
int main(){
 init();int n,m,N;cin>>n>>m>>N;V p(m);for(int &x:p)cin>>x;
 for(int s=0;s<3;s++){V e,q(p.begin(),p.end()-2+s);assert(stdize(q,e)==n);}
 vector<F> acc(3,F(1<<(n-1)));
 for(int i=0;i<N;i++){
  int h,w;cin>>h>>w;
  V sel;bool hit[2];
  for(int j=0;j<m;j++){
   int a=p[j]&0x15555,b=(p[j]>>1)&0x15555,c=h&0x15555,d=(h>>1)&0x15555;
   bool inside=!__builtin_parity((a&c)^(b&d))&&!__builtin_parity((a&d)^(b&c)^(b&d));
   if(j<m-2){if(inside)sel.push_back(p[j]);}else hit[j-m+2]=inside;
  }
  int id=-1,t=0;
  for(int s=0;s<3;s++){
   if(!s||hit[s-1]){
    if(s)sel.push_back(p[m-3+s]);
    V e;t=stdize(sel,e);assert(t<n);if(t)id=flags(t,e);
   }
   if(t){auto &f=fs_ref(id);for(int j=0;j<(int)f.size();j++){
    U v=f[j]*w;acc[s][j]+=v;acc[s][j|(1<<(t-1))]+=v;
   }}
  }
  if((i+1)%3000==0)cerr<<"orbits "<<i+1<<"/"<<N<<endl;
 }
 for(auto &f:acc){
  f[0]=1;for(int s=1;s<(int)f.size();s++){int j=32-__builtin_clz(s),d=((1<<(2*(n-j)))-1)/3;assert(f[s]%d==0);f[s]/=d;}
  for(U x:f)cout<<x<<" ";cout<<endl;
 }
}
'''
driver = r'''
from itertools import product, permutations, combinations_with_replacement
from functools import reduce
from operator import mul
def columns(p):
 A=[i for i,(a,b) in enumerate(p) for _ in range(a)]
 B=[i for i,(a,b) in enumerate(p) for _ in range(b)]
 edge=[(i,len(A)+j) for i,a in enumerate(A) for j,b in enumerate(B) if a!=b]
 O,E=[],[];c=[0]*4
 for tail in product((1,2,3),repeat=len(A)+len(B)-1):
  v=(1,)+tail
  if any(v[i]==v[j] for i,j in edge):continue
  t=len(set(v[:len(A)])&set(v[len(A):]));c[t]+=1
  (E if t==3 else O).append(sum(x<<(2*i) for i,x in enumerate(v)))
 assert c==[2**len(A)+2**len(B)-2,2*sum((2**a-1)*(2**b-1) for a,b in p),0,2]
 return O+E
def orbits(p):
 sizes=tuple(a for a,b in p)+tuple(b for a,b in p)
 ms=((0,1,2,3),(0,2,3,1),(0,3,1,2))
 groups=[]
 for flip in range(2):
  for perm in permutations(range(3)):
   ix=tuple(perm[i%3]+3*((i//3)^flip) for i in range(6))
   if tuple(sizes[i] for i in ix)!=sizes:continue
   odd=sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))%2
   groups.extend((ix,tuple(mult[x] for x in ((0,1,3,2) if odd else (0,1,2,3)))) for mult in ms)
 choices=[list(combinations_with_replacement(range(4),k)) for k in sizes]
 allblocks=set(itertools.chain.from_iterable(choices))
 trans={(g,b):tuple(sorted(g[x] for x in b)) for _,g in groups for b in allblocks}
 sizes_orbit={b:math.factorial(len(b))//math.prod(math.factorial(s) for s in Counter(b).values()) for b in allblocks}
 seen=set();ans=[]
 for b in product(*choices):
  if b in seen:continue
  orb={tuple(trans[g,b[i]] for i in ix) for ix,g in groups}
  seen.update(orb)
  w=len(orb)*math.prod(sizes_orbit[t] for t in b)
  h=sum(x<<(2*i) for i,x in enumerate(itertools.chain.from_iterable(b)))
  if h:
   assert w%3==0
   ans.append((h,w//3))
 assert sum(w for _,w in ans)==(4**sum(sizes)-1)//3
 return ans
y=sp.Symbol("y")
def analyze(f,r):
 h=f[:1<<(r-1)]
 for i in range(r-1):
  for m in range(len(h)):
   if m>>i&1:h[m]-=h[m^(1<<i)]
 assert min(h)>=0
 g=[0]*((r-1)//2+1)
 for s in range(1<<(r-2)):
  if not s&(s<<1):g[s.bit_count()]+=h[(len(h)-1)^s]
 q=sp.Poly.from_list(g,y,domain=sp.QQ);sf=q.sqf_part();z=0
 while q.eval(0)==0:q=q.exquo(sp.Poly(y,y,domain=sp.QQ));z+=1
 if z:sf=sf.exquo(sp.Poly(y,y,domain=sp.QQ))
 seq=sf.sturm()
 def var(t):
  v=[sp.sign(p.LC())*(-1)**p.degree() if t==-sp.oo else sp.sign(p.LC()) if t==sp.oo else sp.sign(p.eval(t)) for p in seq]
  v=[x for x in v if x];return sum(a!=b for a,b in zip(v,v[1:]))
 V=tuple(var(t) for t in (-sp.oo,0,sp.oo))
 cuts={7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}[r]
 return g,V,z,bool(V[0]-V[1]==sf.degree()),tuple(int(sp.sign(q.eval(t))) for t in cuts)
def run(exe,p,limit):
 cols=columns(p);orb=orbits(p);n=sum(a+b for a,b in p)
 print("profile",p,"orbits",len(orb),"columns",len(cols),flush=True)
 data=" ".join(map(str,[n,len(cols),len(orb),*cols]))+"\n"+"".join(f"{h} {w}\n" for h,w in orb)
 t=time.monotonic()
 proc=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE,timeout=limit,check=True)
 rows=[list(map(int,l.split())) for l in proc.stdout.splitlines()]
 assert len(rows)==3
 for s,f in enumerate(rows):
  assert len(f)==1<<(n-1) and f[1]==len(cols)-2+s
  results=[analyze(f,r) for r in range(7,n+1)]
  if n==7:assert results[0][0][0]==[101228,135297,174081][s]
  print("stage",s,"flats",[f[1<<i] for i in range(n-1)],"results",results,flush=True)
 print("secs",round(time.monotonic()-t,1),flush=True)
'''
exec(driver)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"f.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17",str(path/"f.cpp"),"-o",str(path/"f")],check=True)
    run(str(path/"f"),((1,1),(1,1),(1,2)),15)
    start=time.monotonic()
    for p in [((1,1),(1,1),(1,4)),((1,2),(1,2),(1,2)),((1,2),(1,2),(2,1))]:
        remaining=260-(time.monotonic()-start)
        if remaining<30:break
        try:run(str(path/"f"),p,remaining)
        except subprocess.TimeoutExpired:
            print("incomplete",p,flush=True)
            break
```
