```python
import base64, itertools as it, zlib, time
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np

# Separate the two pentagons. Test whether a pentagon of arbitrary census
# minima can guarantee a prescribed word on its five spokes. Unlike the
# low-arm test, BOTH joins around the pentagon are unrestricted.
s=r"""c-m!HO_Src5xvi^&`%g?wHx`=0HHBRaVOAN2W87u24#9`s+_}Al6!u8-s^5qlv8_{Wj~_P-~Fic-_7>v<?nxH{`vQhEB@r}&r_N=x2JqMjhA_|h3L1Me~g>2Pea#_mp|&1H@m0d=YB|++r*>8&v@Z`{m7g7X~;bGdC_-zzF+M9VW9k+H;1R;6!8BKo_)qc#!HD0&~)na<vsEQkyE;)F~KZ_aLH@ICA<C8@QdC!=MDb<o8;^FaHF=bPotQPeH{X>9fO%R)VE-G?5~%XSpQMSusJ;A+0^#-j1!%x;3Vg;*+1irE+qB(dQ^>Fp9@SpN$KrzOf%3+KEgFV7Ca6C=oXI*9hH?MOx4Hl^3exa<BzW;1MT?uGaZ4g@l0E12r316h``l04YcGwK(M228QvZd;oFPa)|+iZ#qCfyi2HWd>jp%6P6!Q5eaEA{-1Fscctk!E5_FAr7I*8}+~aOsb&{lcVi>l3R9ubSGq5LN9z$Q~%rg|8f@m&zU{3|X?kl+Ot36+Cz+dk8Wmf#Cnc?$$G=*EWAe(oYv84&UAeEC^{LP<LVVEp)sHVafZoF~U=S$M(qq<OqF61j*M7@o_X#8h$>1kwLjUf)9-EV@L%g6C9_#Pye&u;TK2wvr08>3vLYUC)TBTTbNw<guXVWGxaGNezh!7BjOTFOn|G^tf&2sj-ojC&0|gGHT3$Wm2@U*kO~qg-+R%k%SL5woO6DFtS!3`#3yIgQQK=oMpc#>y(Yi)q2A7VK8C5+bE&{@2+2hjaSg%)|XPMe8{Ej1|JI316a62vJh+AuG#^wJfp}>#u<krANC1RcdioHf>JLq1I}0w7b7-O~@426ml%Vz3fB=k4LPXncgwE)~Ocyy~!3A{Thyk(ISNSWKX6J4e>Wq)&Th+33yXR#&WyJU?kqt072I0lq#$8Y=v;xs<0rxBmBN<eh(&lm#If}$%iV`<Zvp_H4H(596dQccQU+z-_fn)fEhVYV0+e}FJep;inEG$Dy@83ID8P}?9%K_iK-pcF4d4(;jpa60Ly5?S~!Sw^1)Z1UVHTL%_fw5o<;rY@4i|s!-2t4#L;CbQdw&AtCPV}G+2sqTovqY5f8Byti7tWfPAEwqu0VRBU?uHCgrFMylPlX%A8jyx;)8eu#^l)#*59+PExUZ)SW589T`V66A91WnC6b&0%@Cwot(uY1Yz^2Q;)u=FeM+Z59f1nFGH;!b_#V$N<XOURwXB`?>vSxE7`0!*+&Xmp@rvvUtaw{KD_L83Y}V{0}KB_uiDV!w}^j?qSvLo)QL)qP@2<9s+$AF+C@!_h9TH6zXlA0+<eoOQYnPmpe@C<5^c!K=OBv#CT48qlbJa*X|f#yS!o6Y?g@>qNtbuMEUg9(i*Op*gTo+qAvYa_<^VGu3I<%g=3|JFQ}3|73t>OJXvKC4MoBOfq>I+Trz~xCtxBU8@r4JC#l|aycmKQloAi^mTU~1No~&9i5h!J|>|F|%vc6kQYT`>|tYdHG?s|2D#&R?bbgIv4)lFy>2k%aWNms2LO=zc?lWL}F2iZl}BC*m|Y{yU6$+0h2$Y4=hZ*5_d0WqkmRJStPD@+|~HCsk(RSU|ulQAY;go`+4#Mx^2Ym@34$C!Glz9fp=mjt)=RA3Eg6XYm(S$6CVQ6Tp+xwUwLe3rKwtQH%@?VzgU7RfLu$JVGEayd0sez`NlGgiK&cS+J|42mepsT{x^7vfd&WLvtBeXwP!@5*bGGupfemqA5czS-D+33d&R1RwoQIOddOqGdrXuCzF(X7QoPb$^kHn0)7&e(2B$yc##$%zZ=dzM#TJ_(EOUHKZ^-ef*>O$RoyXva_2x&=Z3q(lWNRU=(XwwvMa`z*JKS<cR?C+nO1CDxfEP=Zo%qM!BahJHr5E&+;5Sma#1nTP$YTH^{xS$w=bh)uIV=gsdiDYfVxvtu8oSo$%;F15Z-O^j%b+5tpfA7&9?0H*FEx&eAn)2wF8t2-6T}5Miq(kSLKAiMq;#S=$<dK5NKSnE%6b1L}1JoR=dw;VeyRy@-B{?4KQS0*9)r#l8g|flrh`$#!O^Q0soRZ4g-f?p71IE>_b7Gk{TRp|Pm#O`c?}>DbELSftz`y16@S7o-iEcZ>ip=!jwSP);!huR-OH&i1g4C#jQ;fUfP>qC0ky-$lE|xn*{4X+^U$O)RsF3CyLMR{hkq4iu%h69!7(bh#XNpaUmntjWPPeQCekTgIWxW(FBt#!q)|W(idF2Kfwm7XOODpggl<@Vx~0vbMPH^!rdk40Co8Gz6|sL@MhS9sJTIU;yS+(E|Ybd!X3gW)W`geZlG0LypjHomCx?d0A+VuuuWCMbqh+W)H(yCy<TpSwm_!Ja9u4qx_R|2XaihWb{(FGpl`w@&r62m%zADexUtxF!{U5S=6leqshJ8$rP7ze=3Nytd{yzw5gvBSiEb1mH~;QQ#2)hFRa4t;fq0yy`dmA<BaaRLP{5vQL#WVD_C#@a`7{vwllvw;H*(}u%G4VYengxXtGG<ELqzHA)PBq=l&0|P9S&6{ODgHuz+>iEcj`;=zF-a8qtQwf5}l+>YRIuE|)hsdTXyCaL^CbK-(f~#wx7v%Q7q1td)@bN6X2fAIc|cH_HdwYYzHLQE~E`Nw(3eb7ZCcL?B2bKpf*<f(~d}*T9x?a1AGs<fccaTdx36ZB8lW^yO~AEXvUaj`B<L@&}_7|31ENmz^V=(+dH;aIo&58^q;;C8p2>18rHY5fW7BJ8Q=-bQS?adt>BX!s8JlRgrRjM2alR`Uhp80OA1C`4<QSIMB3?{`?ifWRhz>w-Rl<TJ#i$Vz+rX#Lo!kR9kd*L^rInZfsce$o%{OF+R-*S9eY8LxqRb?!2mjb4#@W$b)`GB<=(qjtZdB;);yxP-#HA15g!O8yI5sl!{%l=XgB%6pV88Gc3XFP7&qY_iIp62dx7BIwpD#)q*aiqZJ$Jf+#7_-)6LOJkSamSLbgzx?{hrkgFYvc4+HzD``8?7={B2#aI9Liz=lA_JdKbaoT))UX<|?M`p6J)tO%v5uPc&Ifx`t1JoNed0xCpv{~F{i>CuoQakg4Ze2w{34^HF9_hm!Vc3MttEIMo1W=t$fOmIg8Z^r7NJB6pB)8}&Et*$IGk~;+ztA4m5Y#!ejLAEM0i#go=^@F=j2l0`9wKVQOcrD*HWID71(!C~n%wWWtnNtk#or&);^h)0W>`D?K_FkG->i`<sR<A1^>os|_aZIkryUkt(6U`V1Z&4no@M9!1tJjvnd&^B4J!C{22|6VEeS`0UnIQ9e|0bGuggrNJR%XpAnFGu{&_g>NGC*&XjLos)ko>W1~UX7rYMaLEzF4*CeLSsKmlPKLNvD#)xKtNkq)oUKdb%+RSn*!"""
spec=[(g,int(m,16)) for g,m in (l.split() for l in zlib.decompress(base64.b85decode(s)).decode().splitlines())]
R=list(it.product(range(2),range(3),range(4)))
rt=np.array(list(it.product(R,repeat=3)),dtype=np.int8)
def bits(b):
    return int.from_bytes(np.packbits(b.ravel(),bitorder="little").tobytes(),"little")
def cube(n):
    return np.unpackbits(np.frombuffer(n.to_bytes(1728,"little"),dtype=np.uint8),
                         bitorder="little").reshape(24,24,24)
@lru_cache(None)
def pathbound(ds):
    b=np.ones(len(rt),dtype=bool)
    for (i,j),l in zip(it.combinations(range(3),2),ds):
        b&=(rt[:,i,1]+rt[:,j,1]<=3+l)&(rt[:,i,2]+rt[:,j,2]<=4+l)
    return bits(b)
@lru_cache(None)
def accepts(i,a,c,d):
    return bits(((rt[:,i,0]==a)|(a>=2))&(rt[:,i,1]<=c)&(rt[:,i,2]<=d))
def profile(G,p):
    vs=list(G);dist=dict(nx.all_pairs_shortest_path_length(G))
    ball={(x,r):sum(1<<j for j,y in enumerate(vs) if dist[x][y]<=r) for x in vs for r in range(4)}
    order=[];done=0
    while len(order)<len(vs):
        x=max((x for x in vs if x not in order),key=lambda x:tuple((ball[x,r]&done).bit_count() for r in (1,2,3)))
        order.append(x);done|=ball[x,0]
    ms=[0]*4;cs={};rows=set()
    def f(i):
        if i==len(vs):
            rows.add(tuple((cs[x],0 if cs[x]==2 else 1 if ball[x,1]&ms[2] else 2,
                           0 if cs[x]==3 else 1 if ball[x,1]&ms[3] else 2 if ball[x,2]&ms[3] else 3) for x in p))
            return
        x=order[i];b=ball[x,0]
        for c,r in enumerate((1,1,2,3)):
            if ms[c]&ball[x,r]:continue
            cs[x]=c;ms[c]^=b;f(i+1);ms[c]^=b
    f(0);t=0
    for a,b,c in rows:t|=accepts(0,*a)&accepts(1,*b)&accepts(2,*c)
    return t&pathbound(tuple(dist[x][y] for x,y in it.combinations(p,2)))
t0=time.monotonic();items={}
for g,m in spec:
    G=nx.from_graph6_bytes(g.encode())
    for v in G:
        if m>>v&1:
            F=G.copy();p=sorted(F[v]);F.remove_node(v)
            a=cube(profile(F,p))
            for k,perm in enumerate(it.permutations(range(3))):
                items.setdefault(bits(a.transpose(perm)),(g,v,k))
assert len(items)==1919
bare=profile(nx.empty_graph(1),(0,0,0))
def minima(ts):
    ms=[]
    for a in sorted(set(ts),key=int.bit_count):
        if not any(a&b==b for b in ms):ms.append(a)
    return ms
def rows(t):
    return tuple((t>>(24*i))&0xffffff for i in range(24))
mat=[]
weights=[]
for h in range(24):
    vals=[bits(cube(t)[:,::-1,h]) for t in items]
    mm=minima(vals)
    mat.append(tuple(map(rows,mm)))
    weights.append(len(mm))
for h in range(24):
    mat.append((rows(bits(cube(bare)[:,::-1,h])),))
print("Minimal transfer matrices for each single spoke promise:",weights,flush=True)
# First fix one cycle edge as well as the spoke word. Propagate ALL possible
# reachable-state sets and keep the inclusion-minimal sets; no random search.
@lru_cache(maxsize=60000)
def step(h,z):
    if not z:return (0,)
    pos=[i for i in range(24) if z>>i&1]
    out=[]
    for M in mat[h]:
        y=0
        for i in pos:y|=M[i]
        if not y:return (0,)
        out.append(y)
    return tuple(minima(out))
@lru_cache(maxsize=80000)
def advance(h,zz):
    u=set()
    for z in zz:
        ns=step(h,z)
        if ns==(0,):return (0,)
        u.update(ns)
    return tuple(minima(u))
def certify(word):
    for st in (5,6,17,18,4,7,16,19,1,2,13,14,0,3,8,9,10,11,12,15,20,21,22,23):
        zz=(1<<st,)
        for h in word:
            zz=advance(h,zz)
            if zz==(0,):break
        if all(z>>st&1 for z in zz):return st
    return -1
# A pentagon may have any number of bare vertices. Label nonbare by 0 here,
# bare by 24. Up to low exchange and dihedral symmetry use a fixed sign or
# cleanliness word only once, but try all possible cuts of its pentagon.
words=list(it.product((5,6,17,18),repeat=5))
def dih(w):
    return {s[j:]+s[:j] for s in (w,w[::-1]) for j in range(5)}
def find(word):
    for w in sorted(dih(word)):
        st=certify(w)
        if st>=0:return w,st
    return None
def check_masks(masks):
    proved={};examples={}
    for m in masks:
        seen=set();ok=[]
        for w in words:
            q=tuple(x+24*((m>>j)&1) for j,x in enumerate(w))
            p=min(dih(q)|dih(tuple((x//24)*24+(x%24+12)%24 for x in q)))
            if p not in seen:
                seen.add(p)
                z=find(p)
                if z:examples[p]=z
            if p in examples:ok.append(w)
        proved[m]=set(ok)
        print("Bare mask",m,"universally realizable fixed low-spoke words:",len(ok),
              "by number of D-clean spokes:",sorted(Counter(sum(x%12==6 for x in w) for w in ok).items()),flush=True)
    return proved
# If no fixed word works, also test flexible spoke signs on one side. Signs
# there may be chosen by the local witness, provided the other side can take
# every resulting sign word with complementary clearances.
masks=[0,1,3,5,7,11,15,31]
proved=check_masks(masks)
def canonmask(m):
    return min(sum(b<<i for i,b in enumerate(s)) for s in dih(tuple(m>>i&1 for i in range(5))))
def works(mask,word):
    for w in dih(tuple((mask>>i&1,word[i]) for i in range(5))):
        m=sum(x[0]<<i for i,x in enumerate(w))
        if m in proved and tuple(x[1] for x in w) in proved[m]:return True
    return False
P=nx.petersen_graph()
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
cert_masks=set();table={}
for m in range(32):
    for n in range(32):
        key=canonmask(m),canonmask(n)
        if not proved[key[0]] or not proved[key[1]]:continue
        for w in words:
            if works(m,w) and works(n,tuple(23-w[2*i%5] for i in range(5))):
                # n labels the inner sites in cyclic order 0,2,4,1,3.
                baremask=m|sum(((n>>i)&1)<<(5+2*i%5) for i in range(5))
                cert_masks.add(1023^baremask);table.setdefault(key,(m,n,w))
                break
covered={sum(1<<p[u] for u in range(10) if m>>u&1) for m in cert_masks for p in aut}
print("Expanded-site masks certified for arbitrary census substitutions:",sorted(Counter(m.bit_count() for m in covered).items()))
print("Template examples:",table)
print("seconds",round(time.monotonic()-t0,2))
```
