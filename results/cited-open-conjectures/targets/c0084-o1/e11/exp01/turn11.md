```python
import base64,zlib,time,hashlib
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil,prod

enc=b'''c-nnfZI9bF68`RAq3a<9DbpL<o68mUGPuplCPmRJdS?V}1R;<m+ACX@6^YWWH^_hQGeb$XvuTjP;>&PmIP=U4caZLieQCYC-W3Ngs=T}ytjhh)ORXvGexFrdOHq{jq>ioIUDbJfwwsmp$2f{_&ERJ(CTfg-6FK*;wHVRtl4mbzi>4!*{pJWqmoyzDX65Y~@lMrpHt-^~RIy6*yZOC3=z3lnTbH>P`S-)6e^4>LiGOg1b~yCQ`5~iLYOQYdFUNxh2iGd{SNPt7fdPXxzAJohnNgZU{5c=1BR?4}{kY?k_*P+#pBO)pZwEIz_&FS`_NDg@9K0Kxr^#EIh->wd7<#{I*7B{yI9++adimZu>YIzGC`_J+U*%wx>d)_HDW6Xjvor9EDI;sdjr=m$SsetcG-#QHM@cts>{JK`Ym;js-~t8e-$JPbIRxYDlkv+?I<r^S6rxrYsS0z$ZuR^R^{3is@CmALPR4+5Zi3rT3G7JO+2ei~tHUr+JBz(w14FEIVCy0?BF(LMxEf1V?12<x_Ywl6lxOOa68q&w6zW#N_;S{A7d}fZAeELSi77%za(c(NQE5fpsl9>Pjni`zwsM>^ipRzzul%l^%binpX)bX1cbuF8UQI9#6-Eb)Ca{!zG49kVl=H#wiX_QU`R*K)fW&gYw-u}pY_qK=(&?halz%VV-)U?8%;f9yOZ4VGxkf9xs&^t<Rw9LlTj+*Cj6ouwKAlWui<~W8mep_)k~+#nt~zY%d=6ZySL!to-p9u^;^Gw${Sx2TgS^re!rCO_bAOt-=Zx$AD$_GhevyOMo%?suz37hy=_x*2J(&~P=Y(@!0S#$c>Ca!j5mTyh(yz&uqe}onyi}B6pay%i(#|t&fGFo*8P4Bp246$ICjLOReotP{&Ak;7vyX^5FGg^-XR^w8?k=NK0_hZN%|qi0<jP$o;HLldX;A!kpPM$k>Y@;Lq#sz{Y0dFBK7t%`=})Fg4*3vGCIeiBRjXKX#U73FwGo$+*f3}~ZtoDc@`~qo1eAT2XqI@~oxkk@d0!)ggwC3`N1lKVS#PUd7{3jsVMrOkp>P|jx4~>0%6Y9C4gQn{=(7!7<iINxXEaiO)@WxmJ52pQh8zD+mL^iQk&2VvLt2Quf-lG!(5TCR4e_dp7x8iSuY3N-wGLkeVNBJ;=olbw6I|t>vIzA`XK7_cTf9VnUsamIL{?K2?vb?e;vy=`=pX_%WtWZo)r!)M98Jb<h^#Pr-VP^Wn_bwHPF$!GdngR?Ljs&UmxH1}(#`>rJTZMpw7@(^{#j1^CX{Tn#O*jm4!mq%RV3%Zl=}+#1~KXWKYJ#XlmC;PH&K=*kI9H;i2~kc$OlE&mFHQ~-H4$<L2=a?z{7#%RcC`)yw7c#*9K$@2ffo=PEIBX<s-Q9^7`?zXZ0cg63Z}Hhas;(yzM}6D$n!ydO?Y5{}Ad$d0ee@aP3FKm;Q2Ofm8=Vs>d!p5(r<bqJR|XWJFbkj)%(t9hWck*o*SSqeR9FSNb^<lHG%uYGu+^k3QN`tkM98h6>@_E21*WGLuo@aV#s5+^gik#-{XvOE)@5{p23ek{sG3zUk7TN1VDCX+w*D5mHsU&VAeEeS7Y{hBJjDdC}HknsE-DP}4=u>C`)ykbaLPg}Ob@c9ZFN+!h;?*+|4up|<AG!Bl<J4!S-zC`lm?eG`%$YzLiu#3?5~Fq>f$&PaEtfncBnJ0cB7AQ@U*=jl_ch%-lj=Mqd#75x`b#(J*ns7xN|>7wOCS5BF{dJ*r7gXlGDI<49qcr~7ZG?<0@28b~8Woe?VOK{$g+G};a(#@G>54)(^o|@v>Gd1~%?NB>Iti~s~2{E_k2z(qm=!sU7N2HU#A?3Q1Me!CcJ?VIx`B@t60tijU2+%x<Ax`JVILfQGnL){Uul9u{rbbgNy~nNLm{UB_es2Y%dNf-_#3Sn)`4u@?xZAsW-gbW(A~szeM60|iqdRAN68>Jh>vg*X^|r|)TGkA8v+wBydqVMV4{~sHB}e>y{!}hIdjJdH_fkbtxxo_447CK!aFWK9OIvYA^!2x=`<-+~?TPN@xHY)#%x-B)4Till<&Q$F##cJVU^ThYxM{#`#EdlyNriQ3%=hAr%9L|1B2|+ADpf?CdnrdLN<ym36`ZH>V%P!*4S=A7-tWwYJ;sis{N?2&dsSzdaH?EXw^3o#WLOWIQw_X)q)*a^oS)4%OmR#BIl3s$BfRdDQHqHBI~Fq3Ig&KW2ukt{T71%OeI!uIqv3OZIYiwDeVg~m-xNLhK{zY_C_dr!B2|wd1`r_8`OuN6Pha&OU{U~i%hXn)xj=5B%eufOi$nWLPZYNIWddLRkfqjU<_Bjv*Wk9Cdp(f7yZB1h=3`lB2JI%CQ10(gWC9oDA5XfFIXP{t0U^u&lk*fc2F<Z+JkDE<HrNCz+TV8oM6*!<$alH~7-E%C6Uk;rdk_X`b1datXUT@3>R!OC=UGW_?p1TpydDr`IM4UxF3PlM4r<iglZ(AtyGDw4@C-v0$J_6GtqPgcs)eS<+^D7(9X;kSnuPP#@77<S(i0(SqaIDT*SH!}kF&UHUjdW3^)<HV3;y)IOH{PA^s?<-wwhkOSRVmfc)k(DD6G3CX6qPlpG?oY7~-}&=IHIyr_<r2<%#g2`Diy!fWkyi{oN>6Q$HVF`a4JQN>h{46$jNfs!1&8Z%+0m-5zX^Bu*>ugC5~dz91X<NzBh(AG;_8JN*F}_tj|Ozj3teyq&uQcLCfX(P+UVY@T1tb#An^=t(KW1Sr8elTQ{JeHPt6JKi6gC>gMTe9VoKuCVeSng<Kn$$cU$`|Rr@6e4gz*WQqG)JCx>@dSQ@qO(vRP96|MKi~+{r@{8^ew-*ODk$WuSi9<SDd!0f6ZLP`Kj1Oj#u&JtM-Q{_1MHj1x!3&Ntc{-dg?`1CPG0CYJg|N|T=<FB9~@%nO;s5S1*1B%LO6clEmaW8-V#*8aqoY6*Qn0vy-B?4HeFfeRi=S*8D1OZ+Mo)WDotvXqBufMkK?*zUG1&$s%VFweO<=pf;j!ZKsJNEc8{NpiEY}Lk=yr{k%jTv_iVH>UW5I8nLa@9Z~wbs2lS6qG*+lK$N^kOaG&;xO&46IdBudMoiY>muZkrt5#6kdytGR=%URc%acs|)@Xnk_JG(47E|$QI-VDBG2OWF+`J`muaPc#f{zmoH$_1Lonh+#UpQ-o^{sLwGqw)'''
engine=zlib.decompress(base64.b85decode(enc))
exec(engine)

driver=r'''
from fractions import Fraction as Q
from math import ceil,prod
from collections import defaultdict, Counter
import time,hashlib
U=(1,0,1,0);V=(0,1,0,1);X=(0,2,1,0);Y=(2,0,0,3)
bases=[("center",(i,j,0,0),(U,V)) for i in range(4) for j in range(7 if i==0 else 5)]
bases += [("short",(0,t,0,0),(U,V,X)) for t in range(7)]
bases += [("long"+str(r),(a,0,0,r),(U,V,Y)) for r in range(3) for a in range((2*r+2)//3,4)]
assert len(bases)==38
# Overapproximate all net shifts, including the possibly impossible joins.
shifts={(0,0)}
for row in rules:
 for gap,j,c,d,*_ in row:
  shifts.add((c,d))
  if gap==1:
   shifts.update((c+e,d+f) for _,_,e,f,*_ in rules[j])
@lru_cache(None)
def axisdata(rs):
 sl=[slack(r) for r in rs]; out=[]
 assert all(min(v)>=0 for v in sl)
 for opts in ends:
  pair=[]
  for opt in opts:
   ss=[min(Q(v[i],t) for i,t in opt) for v in sl]
   assert all(x.denominator==1 and x>=0 for x in ss)
   common=[(i,t) for i,t in opt if all(v[i]==s*t for v,s in zip(sl,ss))]
   assert common
   pair.append((list(map(int,ss)),common))
  out.append(pair)
 for k,r in enumerate(rs):
  assert sum(p[0][k] for pair in out for p in pair)==10*r[0]+6*r[1]
 return sl,out

def caps(base,rs):
 sl,data=axisdata(rs);cap=[1]*len(rs)
 for dc,dd in shifts:
  a,b,c,d=base; w=(a,b,c+dc,d+dd); G=slack(w)
  for k,r in enumerate(rs):
   for val,inc,lb in zip(w,r,(3,3,3,7)):
    if inc:cap[k]=max(cap[k],ceil(Q(lb-val,inc)))
   for i,inc in enumerate(sl[k]):
    if inc:cap[k]=max(cap[k],ceil(Q(6-G[i],inc)))
  for opts,pair in zip(ends,data):
   lower=1
   for opt,(ss,common) in zip(opts,pair):
    upper=min(Q(G[i],t) for i,t in common)
    lower+=min((G[i]-6)//t for i,t in opt)
    for i,t in opt:
     for k,s in enumerate(ss):
      excess=sl[k][i]-t*s
      if excess:cap[k]=max(cap[k],ceil((t*upper-G[i]+6)/excess))
   # Once a direction grows, ensure its unclamped count is nonnegative.
   for k in range(len(rs)):
    slope=pair[0][0][k]+pair[1][0][k]
    if slope:cap[k]=max(cap[k],ceil(Q(-lower,slope)))
 return tuple(cap)
def geom(v,rs,ks):
 return tuple(x+sum(r[i]*j for r,j in zip(rs,ks)) for i,x in enumerate(v))
pop=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def nb(t):return int(pop[t].sum())
def checkboxes(selected):
 work=defaultdict(set); sha=hashlib.sha256(); manifest=[]
 for tag,v,rs in selected:
  cc=caps(v,rs);manifest.append((tag,v,cc))
  for ks in product(*(range(k+1) for k in cc)):
   a,b,c,d=geom(v,rs,ks);work[a,b].add((c,d))
 print("box manifest (last value on each axis represents the infinite tail):",manifest,flush=True)
 nsamp=sum(map(len,work.values()));print("distinct representative geometries:",nsamp,flush=True)
 start=time.monotonic(); tot=Counter()
 for a,b in sorted(work):
  @lru_cache(None)
  def cl(c,d):return classify(a,b,c,d)
  @lru_cache(None)
  def mark(c,d):
   J,P=cl(c,d); R=J^P
   if not R.any():return zmask
   out=zmask.copy()
   for dc,dd,gap,src,dst in edges(min(c,3),min(d,7)):
    if R[src].any():out[src]|=cl(c+dc,d+dd)[1][dst]
   return out&R
  for c,d in sorted(work[a,b]):
   sha.update(f"{a},{b},{c},{d};".encode())
   J,P=cl(c,d);R=J^P
   tot["representative geometries"]+=1
   if not R.any():continue
   M=mark(c,d); clean=R^M
   tot["regular"]+=nb(R);tot["regular with short detector"]+=nb(M)
   if not clean.any():continue
   for dc,dd,gap,src,dst in edges(min(c,3),min(d,7)):
    if gap!=1:continue
    cand=clean[src]
    if not cand.any():continue
    jm,pm=cl(c+dc,d+dd)
    assert not (cand&pm[dst]).any()
    if not (cand&(jm^pm)[dst]).any():continue
    bad=cand&mark(c+dc,d+dd)[dst]
    if bad.any():
     k,byte=np.argwhere(bad)[0]; bit=int(bad[k,byte]); z=int(8*byte+(bit&-bit).bit_length()-1)
     print("SHORT-CLOSURE OBSTRUCTION top,x,y:",obj(*states[z],a,b),
           obj(*states[src[k]],c,d),obj(*states[dst[k]],c+dc,d+dd),flush=True)
     raise SystemExit
  tot["geometry classifications"]+=cl.cache_info().misses
  cl.cache_clear();mark.cache_clear()
 print("closure query UNSAT:",dict(tot),"representative input SHA256:",sha.hexdigest(),
       "elapsed:",round(time.monotonic()-start,2),flush=True)
'''
exec(driver)
print("engine SHA256:",hashlib.sha256(engine).hexdigest(),"driver SHA256:",hashlib.sha256(driver.encode()).hexdigest())
print("total overapproximating shifts:",len(shifts),sorted(shifts))
print("driver zlib/base85:",base64.b85encode(zlib.compress(driver.encode(),9)).decode(),flush=True)
checkboxes([t for t in bases if t[0]=="center"])
```
