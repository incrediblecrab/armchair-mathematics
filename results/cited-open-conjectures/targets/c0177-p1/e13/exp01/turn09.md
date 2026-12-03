```python
import base64, itertools as it, time, zlib
from collections import Counter
import networkx as nx

# A port sign exchanges A/B on that join only. It never changes a high
# colour or a distance. Test whether exterior-preserving simulation has a
# much smaller basis modulo these signs. Use all previous minimal orbits.
s=r"""c-m!HO_Src5xvi^&`%g?wHx`=0HHBRaVOAN2W87u24#9`s+_}Al6!u8-s^5qlv8_{Wj~_P-~Fic-_7>v<?nxH{`vQhEB@r}&r_N=x2JqMjhA_|h3L1Me~g>2Pea#_mp|&1H@m0d=YB|++r*>8&v@Z`{m7g7X~;bGdC_-zzF+M9VW9k+H;1R;6!8BKo_)qc#!HD0&~)na<vsEQkyE;)F~KZ_aLH@ICA<C8@QdC!=MDb<o8;^FaHF=bPotQPeH{X>9fO%R)VE-G?5~%XSpQMSusJ;A+0^#-j1!%x;3Vg;*+1irE+qB(dQ^>Fp9@SpN$KrzOf%3+KEgFV7Ca6C=oXI*9hH?MOx4Hl^3exa<BzW;1MT?uGaZ4g@l0E12r316h``l04YcGwK(M228QvZd;oFPa)|+iZ#qCfyi2HWd>jp%6P6!Q5eaEA{-1Fscctk!E5_FAr7I*8}+~aOsb&{lcVi>l3R9ubSGq5LN9z$Q~%rg|8f@m&zU{3|X?kl+Ot36+Cz+dk8Wmf#Cnc?$$G=*EWAe(oYv84&UAeEC^{LP<LVVEp)sHVafZoF~U=S$M(qq<OqF61j*M7@o_X#8h$>1kwLjUf)9-EV@L%g6C9_#Pye&u;TK2wvr08>3vLYUC)TBTTbNw<guXVWGxaGNezh!7BjOTFOn|G^tf&2sj-ojC&0|gGHT3$Wm2@U*kO~qg-+R%k%SL5woO6DFtS!3`#3yIgQQK=oMpc#>y(Yi)q2A7VK8C5+bE&{@2+2hjaSg%)|XPMe8{Ej1|JI316a62vJh+AuG#^wJfp}>#u<krANC1RcdioHf>JLq1I}0w7b7-O~@426ml%Vz3fB=k4LPXncgwE)~Ocyy~!3A{Thyk(ISNSWKX6J4e>Wq)&Th+33yXR#&WyJU?kqt072I0lq#$8Y=v;xs<0rxBmBN<eh(&lm#If}$%iV`<Zvp_H4H(596dQccQU+z-_fn)fEhVYV0+e}FJep;inEG$Dy@83ID8P}?9%K_iK-pcF4d4(;jpa60Ly5?S~!Sw^1)Z1UVHTL%_fw5o<;rY@4i|s!-2t4#L;CbQdw&AtCPV}G+2sqTovqY5f8Byti7tWfPAEwqu0VRBU?uHCgrFMylPlX%A8jyx;)8eu#^l)#*59+PExUZ)SW589T`V66A91WnC6b&0%@Cwot(uY1Yz^2Q;)u=FeM+Z59f1nFGH;!b_#V$N<XOURwXB`?>vSxE7`0!*+&Xmp@rvvUtaw{KD_L83Y}V{0}KB_uiDV!w}^j?qSvLo)QL)qP@2<9s+$AF+C@!_h9TH6zXlA0+<eoOQYnPmpe@C<5^c!K=OBv#CT48qlbJa*X|f#yS!o6Y?g@>qNtbuMEUg9(i*Op*gTo+qAvYa_<^VGu3I<%g=3|JFQ}3|73t>OJXvKC4MoBOfq>I+Trz~xCtxBU8@r4JC#l|aycmKQloAi^mTU~1No~&9i5h!J|>|F|%vc6kQYT`>|tYdHG?s|2D#&R?bbgIv4)lFy>2k%aWNms2LO=zc?lWL}F2iZl}BC*m|Y{yU6$+0h2$Y4=hZ*5_d0WqkmRJStPD@+|~HCsk(RSU|ulQAY;go`+4#Mx^2Ym@34$C!Glz9fp=mjt)=RA3Eg6XYm(S$6CVQ6Tp+xwUwLe3rKwtQH%@?VzgU7RfLu$JVGEayd0sez`NlGgiK&cS+J|42mepsT{x^7vfd&WLvtBeXwP!@5*bGGupfemqA5czS-D+33d&R1RwoQIOddOqGdrXuCzF(X7QoPb$^kHn0)7&e(2B$yc##$%zZ=dzM#TJ_(EOUHKZ^-ef*>O$RoyXva_2x&=Z3q(lWNRU=(XwwvMa`z*JKS<cR?C+nO1CDxfEP=Zo%qM!BahJHr5E&+;5Sma#1nTP$YTH^{xS$w=bh)uIV=gsdiDYfVxvtu8oSo$%;F15Z-O^j%b+5tpfA7&9?0H*FEx&eAn)2wF8t2-6T}5Miq(kSLKAiMq;#S=$<dK5NKSnE%6b1L}1JoR=dw;VeyRy@-B{?4KQS0*9)r#l8g|flrh`$#!O^Q0soRZ4g-f?p71IE>_b7Gk{TRp|Pm#O`c?}>DbELSftz`y16@S7o-iEcZ>ip=!jwSP);!huR-OH&i1g4C#jQ;fUfP>qC0ky-$lE|xn*{4X+^U$O)RsF3CyLMR{hkq4iu%h69!7(bh#XNpaUmntjWPPeQCekTgIWxW(FBt#!q)|W(idF2Kfwm7XOODpggl<@Vx~0vbMPH^!rdk40Co8Gz6|sL@MhS9sJTIU;yS+(E|Ybd!X3gW)W`geZlG0LypjHomCx?d0A+VuuuWCMbqh+W)H(yCy<TpSwm_!Ja9u4qx_R|2XaihWb{(FGpl`w@&r62m%zADexUtxF!{U5S=6leqshJ8$rP7ze=3Nytd{yzw5gvBSiEb1mH~;QQ#2)hFRa4t;fq0yy`dmA<BaaRLP{5vQL#WVD_C#@a`7{vwllvw;H*(}u%G4VYengxXtGG<ELqzHA)PBq=l&0|P9S&6{ODgHuz+>iEcj`;=zF-a8qtQwf5}l+>YRIuE|)hsdTXyCaL^CbK-(f~#wx7v%Q7q1td)@bN6X2fAIc|cH_HdwYYzHLQE~E`Nw(3eb7ZCcL?B2bKpf*<f(~d}*T9x?a1AGs<fccaTdx36ZB8lW^yO~AEXvUaj`B<L@&}_7|31ENmz^V=(+dH;aIo&58^q;;C8p2>18rHY5fW7BJ8Q=-bQS?adt>BX!s8JlRgrRjM2alR`Uhp80OA1C`4<QSIMB3?{`?ifWRhz>w-Rl<TJ#i$Vz+rX#Lo!kR9kd*L^rInZfsce$o%{OF+R-*S9eY8LxqRb?!2mjb4#@W$b)`GB<=(qjtZdB;);yxP-#HA15g!O8yI5sl!{%l=XgB%6pV88Gc3XFP7&qY_iIp62dx7BIwpD#)q*aiqZJ$Jf+#7_-)6LOJkSamSLbgzx?{hrkgFYvc4+HzD``8?7={B2#aI9Liz=lA_JdKbaoT))UX<|?M`p6J)tO%v5uPc&Ifx`t1JoNed0xCpv{~F{i>CuoQakg4Ze2w{34^HF9_hm!Vc3MttEIMo1W=t$fOmIg8Z^r7NJB6pB)8}&Et*$IGk~;+ztA4m5Y#!ejLAEM0i#go=^@F=j2l0`9wKVQOcrD*HWID71(!C~n%wWWtnNtk#or&);^h)0W>`D?K_FkG->i`<sR<A1^>os|_aZIkryUkt(6U`V1Z&4no@M9!1tJjvnd&^B4J!C{22|6VEeS`0UnIQ9e|0bGuggrNJR%XpAnFGu{&_g>NGC*&XjLos)ko>W1~UX7rYMaLEzF4*CeLSsKmlPKLNvD#)xKtNkq)oUKdb%+RSn*!"""
spec=[(g,int(m,16)) for g,m in (l.split() for l in zlib.decompress(base64.b85decode(s)).decode().splitlines())]
assert len(spec)==301 and sum(m.bit_count() for g,m in spec)==410

import numpy as np
from functools import lru_cache
E=[(a,c,d) for a,c,d in it.product(range(4),range(2),range(4))
   if (a==3)==(d==0) and (a!=2 or c)]
env=list(it.product(E,repeat=3))
P=list(it.permutations(range(3)))
def mask(xs):
    return int.from_bytes(np.packbits(np.asarray(xs,dtype=np.uint8).ravel(),bitorder='little').tobytes(),'little')
def cube(t):
    return np.unpackbits(np.frombuffer(t.to_bytes(615,'little'),dtype=np.uint8),bitorder='little')[:4913].reshape(17,17,17)
flip=np.array([E.index((a^1 if a<2 else a,c,d)) for a,c,d in E])
ident=np.arange(17)
def transforms(t):
    a=cube(t)
    return {mask(a.transpose(p)[np.ix_(ident,flip if i&1 else ident,flip if i&2 else ident)])
            for p in P for i in range(4)}
D=tuple((a,c,d) for a,c,d in it.product(range(4),range(3),range(4))
        if (a==2)==(c==0) and (a==3)==(d==0))
ax={}
for i in range(3):
    for a,c,d in D:
        ax[i,a,c,d]=mask([a!=e[i][0] and c+(0 if e[i][0]==2 else 1 if e[i][1] else 2)>=2
                           and d+e[i][2]>=3 for e in env])
@lru_cache(None)
def outside(pairds):
    return mask([all(not(x[i][0]==2 and x[j][0]==2 and l==0)
                  and x[i][2]+x[j][2]+l>=2
                  for (i,j),l in zip(((0,1),(0,2),(1,2)),pairds)) for x in env])
def profile(F,pp):
    v=list(F);dist=dict(nx.all_pairs_shortest_path_length(F))
    ball={(u,r):sum(1<<j for j,t in enumerate(v) if dist[u][t]<=r) for u in v for r in range(4)}
    # Single-cross D distance is d_int + 1 + d_ext, hence d_int+d_ext>=3.
    pairds=tuple(min(2,dist[u][t]) for u,t in it.combinations(pp,2))
    order=[];done=0
    while len(order)<len(v):
        u=max((t for t in v if t not in order),key=lambda t:tuple((done&ball[t,r]).bit_count() for r in [1,2,3]))
        order.append(u);done|=ball[u,0]
    ms=[0]*4;cs={};rows=set()
    def f(i):
        if i==len(v):
            rows.add(tuple((cs[t],0 if cs[t]==2 else 1 if ms[2]&ball[t,1] else 2,
                                 0 if cs[t]==3 else 1 if ms[3]&ball[t,1] else 2 if ms[3]&ball[t,2] else 3) for t in pp))
            return
        u=order[i];b=ball[u,0]
        for c,r in enumerate((1,1,2,3)):
            if ms[c]&ball[u,r]:continue
            cs[u]=c;ms[c]^=b;f(i+1);ms[c]^=b
    f(0);t=0
    for a,b,c in rows:t|=ax[0,*a]&ax[1,*b]&ax[2,*c]
    return t&outside(pairds)

t0=time.monotonic();items=[]
for g,m in spec:
    G=nx.from_graph6_bytes(g.encode())
    for v in G:
        if not (m>>v&1):continue
        p=tuple(sorted(G[v]));F=G.copy();F.remove_node(v)
        tab=profile(F,p)
        items.append((g,v,tab,sum(F.has_edge(i,j) for i,j in it.combinations(p,2))))
assert len(items)==410
un={mask(cube(t).transpose(p)) for _,_,t,_ in items for p in P}
assert len(un)==1919
bare=profile(nx.empty_graph(1),(0,0,0))
tri=profile(nx.complete_graph(3),(0,1,2))
small={"bare":transforms(bare),"triangle":transforms(tri),"wedge":set()}
for g,v,t,a in items:
    if a==2:small["wedge"]|=transforms(t)
# Some actual wedge representatives cease to be minimal in the full census.
# If their transforms are not required here, a successful reduction is valid.
small["tree"]=set()
for lens in it.combinations_with_replacement(range(3),3):
    G=nx.empty_graph(1);p=[]
    for l in lens:
        v=0
        for _ in range(l):
            u=len(G);G.add_edge(v,u);v=u
        p.append(v)
    small["tree"]|=transforms(profile(G,p))
def sub(a,b):return a&b==a
res=[];hist=Counter()
for g,v,t,a in items:
    h=tuple(k for k,ts in small.items() if any(sub(z,t) for z in ts))
    hist[h]+=1
    if not h:res.append((g,v,t,a))
print("Minimal deletion orbits simulating each combination of signed prototypes:",hist,flush=True)
print("Residual orbits:",len(res),Counter((len(nx.from_graph6_bytes(g.encode())),a) for g,v,t,a in res),flush=True)
# Count true minima modulo all signed port permutations.
mins=[];seen=set()
for g,v,t,a in sorted(items,key=lambda q:q[2].bit_count()):
    if any(sub(z,t) for z in seen):continue
    orbit=transforms(t)
    mins.append((g,v,a,len(orbit)));seen.update(orbit)
print("Signed nonbare orbit minima:",len(mins),"ordered tables",len(seen),"port-adjacencies",Counter(a for _,_,a,_ in mins))
print("First signed minima:",mins[:20])

# Exact control: classify all signed all-bare Petersen graphs modulo switching.
# Every 2- and 3-packing is empty or a singleton (diameter two).
P0=nx.petersen_graph()
tree=nx.minimum_spanning_tree(P0)
chord=sorted(tuple(sorted(e)) for e in P0.edges if not tree.has_edge(*e))
V=list(P0)
def residual_ok(badsign,deleted):
    low={}
    for s in V:
        if s in deleted or s in low:continue
        low[s]=0;q=[s]
        while q:
            u=q.pop()
            for v in P0[u]:
                if v in deleted:continue
                val=low[u]^int(tuple(sorted((u,v))) not in badsign)
                if v in low:
                    if low[v]!=val:return False
                else:low[v]=val;q.append(v)
    return True
bad=[];hist=Counter()
for k in range(1<<len(chord)):
    twist={e for j,e in enumerate(chord) if k>>j&1}
    n=sum(residual_ok(twist,{c,d}) for c in V for d in V if c!=d)
    hist[n]+=1
    if not n:bad.append(k)
print("Signed all-bare Petersen: chord order",chord,"infeasible masks",bad,
      "ordered distinct high-pair histogram",sorted(hist.items()))
print("seconds",round(time.monotonic()-t0,2))
```
