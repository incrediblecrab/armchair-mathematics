```python
import base64, itertools as it, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np

# Use the exterior-preserving minima: colour these actual deletions first,
# then restore dominated deletions one at a time. Here the local records
# are promises, not guesses of the exact colour of the opposite port.
s=r"""c-m!HO_Src5xvi^&`%g?wHx`=0HHBRaVOAN2W87u24#9`s+_}Al6!u8-s^5qlv8_{Wj~_P-~Fic-_7>v<?nxH{`vQhEB@r}&r_N=x2JqMjhA_|h3L1Me~g>2Pea#_mp|&1H@m0d=YB|++r*>8&v@Z`{m7g7X~;bGdC_-zzF+M9VW9k+H;1R;6!8BKo_)qc#!HD0&~)na<vsEQkyE;)F~KZ_aLH@ICA<C8@QdC!=MDb<o8;^FaHF=bPotQPeH{X>9fO%R)VE-G?5~%XSpQMSusJ;A+0^#-j1!%x;3Vg;*+1irE+qB(dQ^>Fp9@SpN$KrzOf%3+KEgFV7Ca6C=oXI*9hH?MOx4Hl^3exa<BzW;1MT?uGaZ4g@l0E12r316h``l04YcGwK(M228QvZd;oFPa)|+iZ#qCfyi2HWd>jp%6P6!Q5eaEA{-1Fscctk!E5_FAr7I*8}+~aOsb&{lcVi>l3R9ubSGq5LN9z$Q~%rg|8f@m&zU{3|X?kl+Ot36+Cz+dk8Wmf#Cnc?$$G=*EWAe(oYv84&UAeEC^{LP<LVVEp)sHVafZoF~U=S$M(qq<OqF61j*M7@o_X#8h$>1kwLjUf)9-EV@L%g6C9_#Pye&u;TK2wvr08>3vLYUC)TBTTbNw<guXVWGxaGNezh!7BjOTFOn|G^tf&2sj-ojC&0|gGHT3$Wm2@U*kO~qg-+R%k%SL5woO6DFtS!3`#3yIgQQK=oMpc#>y(Yi)q2A7VK8C5+bE&{@2+2hjaSg%)|XPMe8{Ej1|JI316a62vJh+AuG#^wJfp}>#u<krANC1RcdioHf>JLq1I}0w7b7-O~@426ml%Vz3fB=k4LPXncgwE)~Ocyy~!3A{Thyk(ISNSWKX6J4e>Wq)&Th+33yXR#&WyJU?kqt072I0lq#$8Y=v;xs<0rxBmBN<eh(&lm#If}$%iV`<Zvp_H4H(596dQccQU+z-_fn)fEhVYV0+e}FJep;inEG$Dy@83ID8P}?9%K_iK-pcF4d4(;jpa60Ly5?S~!Sw^1)Z1UVHTL%_fw5o<;rY@4i|s!-2t4#L;CbQdw&AtCPV}G+2sqTovqY5f8Byti7tWfPAEwqu0VRBU?uHCgrFMylPlX%A8jyx;)8eu#^l)#*59+PExUZ)SW589T`V66A91WnC6b&0%@Cwot(uY1Yz^2Q;)u=FeM+Z59f1nFGH;!b_#V$N<XOURwXB`?>vSxE7`0!*+&Xmp@rvvUtaw{KD_L83Y}V{0}KB_uiDV!w}^j?qSvLo)QL)qP@2<9s+$AF+C@!_h9TH6zXlA0+<eoOQYnPmpe@C<5^c!K=OBv#CT48qlbJa*X|f#yS!o6Y?g@>qNtbuMEUg9(i*Op*gTo+qAvYa_<^VGu3I<%g=3|JFQ}3|73t>OJXvKC4MoBOfq>I+Trz~xCtxBU8@r4JC#l|aycmKQloAi^mTU~1No~&9i5h!J|>|F|%vc6kQYT`>|tYdHG?s|2D#&R?bbgIv4)lFy>2k%aWNms2LO=zc?lWL}F2iZl}BC*m|Y{yU6$+0h2$Y4=hZ*5_d0WqkmRJStPD@+|~HCsk(RSU|ulQAY;go`+4#Mx^2Ym@34$C!Glz9fp=mjt)=RA3Eg6XYm(S$6CVQ6Tp+xwUwLe3rKwtQH%@?VzgU7RfLu$JVGEayd0sez`NlGgiK&cS+J|42mepsT{x^7vfd&WLvtBeXwP!@5*bGGupfemqA5czS-D+33d&R1RwoQIOddOqGdrXuCzF(X7QoPb$^kHn0)7&e(2B$yc##$%zZ=dzM#TJ_(EOUHKZ^-ef*>O$RoyXva_2x&=Z3q(lWNRU=(XwwvMa`z*JKS<cR?C+nO1CDxfEP=Zo%qM!BahJHr5E&+;5Sma#1nTP$YTH^{xS$w=bh)uIV=gsdiDYfVxvtu8oSo$%;F15Z-O^j%b+5tpfA7&9?0H*FEx&eAn)2wF8t2-6T}5Miq(kSLKAiMq;#S=$<dK5NKSnE%6b1L}1JoR=dw;VeyRy@-B{?4KQS0*9)r#l8g|flrh`$#!O^Q0soRZ4g-f?p71IE>_b7Gk{TRp|Pm#O`c?}>DbELSftz`y16@S7o-iEcZ>ip=!jwSP);!huR-OH&i1g4C#jQ;fUfP>qC0ky-$lE|xn*{4X+^U$O)RsF3CyLMR{hkq4iu%h69!7(bh#XNpaUmntjWPPeQCekTgIWxW(FBt#!q)|W(idF2Kfwm7XOODpggl<@Vx~0vbMPH^!rdk40Co8Gz6|sL@MhS9sJTIU;yS+(E|Ybd!X3gW)W`geZlG0LypjHomCx?d0A+VuuuWCMbqh+W)H(yCy<TpSwm_!Ja9u4qx_R|2XaihWb{(FGpl`w@&r62m%zADexUtxF!{U5S=6leqshJ8$rP7ze=3Nytd{yzw5gvBSiEb1mH~;QQ#2)hFRa4t;fq0yy`dmA<BaaRLP{5vQL#WVD_C#@a`7{vwllvw;H*(}u%G4VYengxXtGG<ELqzHA)PBq=l&0|P9S&6{ODgHuz+>iEcj`;=zF-a8qtQwf5}l+>YRIuE|)hsdTXyCaL^CbK-(f~#wx7v%Q7q1td)@bN6X2fAIc|cH_HdwYYzHLQE~E`Nw(3eb7ZCcL?B2bKpf*<f(~d}*T9x?a1AGs<fccaTdx36ZB8lW^yO~AEXvUaj`B<L@&}_7|31ENmz^V=(+dH;aIo&58^q;;C8p2>18rHY5fW7BJ8Q=-bQS?adt>BX!s8JlRgrRjM2alR`Uhp80OA1C`4<QSIMB3?{`?ifWRhz>w-Rl<TJ#i$Vz+rX#Lo!kR9kd*L^rInZfsce$o%{OF+R-*S9eY8LxqRb?!2mjb4#@W$b)`GB<=(qjtZdB;);yxP-#HA15g!O8yI5sl!{%l=XgB%6pV88Gc3XFP7&qY_iIp62dx7BIwpD#)q*aiqZJ$Jf+#7_-)6LOJkSamSLbgzx?{hrkgFYvc4+HzD``8?7={B2#aI9Liz=lA_JdKbaoT))UX<|?M`p6J)tO%v5uPc&Ifx`t1JoNed0xCpv{~F{i>CuoQakg4Ze2w{34^HF9_hm!Vc3MttEIMo1W=t$fOmIg8Z^r7NJB6pB)8}&Et*$IGk~;+ztA4m5Y#!ejLAEM0i#go=^@F=j2l0`9wKVQOcrD*HWID71(!C~n%wWWtnNtk#or&);^h)0W>`D?K_FkG->i`<sR<A1^>os|_aZIkryUkt(6U`V1Z&4no@M9!1tJjvnd&^B4J!C{22|6VEeS`0UnIQ9e|0bGuggrNJR%XpAnFGu{&_g>NGC*&XjLos)ko>W1~UX7rYMaLEzF4*CeLSsKmlPKLNvD#)xKtNkq)oUKdb%+RSn*!"""
spec=[(g,int(m,16)) for g,m in (l.split() for l in zlib.decompress(base64.b85decode(s)).decode().splitlines())]
R=list(it.product(range(2),range(3),range(4)))
# (permitted low colour, promised clearance to C, promised clearance to D).
# Opposite record: (1-low,2-c,3-d). A port may use a high colour.
rt=np.array(list(it.product(R,repeat=3)),dtype=np.int8).reshape(-1,3,3)
def bits(b):
    return int.from_bytes(np.packbits(b.ravel(),bitorder="little").tobytes(),"little")
def cube(n):
    return np.unpackbits(np.frombuffer(n.to_bytes(1728,"little"),dtype=np.uint8),
                         bitorder="little").reshape(24,24,24)
@lru_cache(None)
def distances(ds):
    b=np.ones(len(rt),dtype=bool)
    for (i,j),l in zip(it.combinations(range(3),2),ds):
        # This propagates incoming guarantees to the other two joins.
        b&=(rt[:,i,1]+rt[:,j,1]<=3+l)&(rt[:,i,2]+rt[:,j,2]<=4+l)
    return bits(b)
@lru_cache(None)
def accepts(i,a,c,d):
    return bits(((rt[:,i,0]==a)|(a>=2))&(rt[:,i,1]<=c)&(rt[:,i,2]<=d))
def profile(G,p):
    vs=list(G);n=len(vs);dist=dict(nx.all_pairs_shortest_path_length(G))
    ball={(x,r):sum(1<<j for j,y in enumerate(vs) if dist[x][y]<=r) for x in vs for r in range(4)}
    order=[];done=0
    while len(order)<n:
        x=max((x for x in vs if x not in order),key=lambda x:tuple((ball[x,r]&done).bit_count() for r in (1,2,3)))
        order.append(x);done|=ball[x,0]
    ms=[0]*4;cs={};rows=set()
    def f(i):
        if i==n:
            rows.add(tuple((cs[x],0 if cs[x]==2 else 1 if ball[x,1]&ms[2] else 2,
                           0 if cs[x]==3 else 1 if ball[x,1]&ms[3] else 2 if ball[x,2]&ms[3] else 3) for x in p))
            return
        x=order[i];b=ball[x,0]
        for c,r in enumerate((1,1,2,3)):
            if ms[c]&ball[x,r]:continue
            cs[x]=c;ms[c]^=b;f(i+1);ms[c]^=b
    f(0);t=0
    for a,b,c in rows:t|=accepts(0,*a)&accepts(1,*b)&accepts(2,*c)
    return t&distances(tuple(dist[x][y] for x,y in it.combinations(p,2)))
t0=time.monotonic();items={}
for g,m in spec:
    G=nx.from_graph6_bytes(g.encode())
    for v in G:
        if m>>v&1:
            F=G.copy();p=sorted(F[v]);F.remove_node(v)
            a=cube(profile(F,p))
            for k,perm in enumerate(it.permutations(range(3))):
                items.setdefault(bits(a.transpose(perm)),(g,v,k))
# Try a simultaneous certificate stronger than testing sample layouts:
# contracts at unassigned nonbare sites must work for EVERY possible piece.
from functools import reduce
from operator import and_
intersection=reduce(and_,items)
bare=profile(nx.empty_graph(1),(0,0,0))
tri=profile(nx.complete_graph(3),(0,1,2))
print("Distinct contract tables on 410 representative deletions with port orders:",len(items))
print("Bare, triangle, universal nonbare intersection sizes:",bare.bit_count(),tri.bit_count(),intersection.bit_count())
print("Universal intersection represented among opposite record pairs:",
      (intersection&bits(cube(intersection)[::-1,::-1,::-1])).bit_count())
P=nx.petersen_graph()
N=[sorted(P[v]) for v in range(10)]
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
# Reuse a site relation on many layouts by assumptions, via reduced
# 3-level decision diagrams. Distinct neighbourhood rows share selectors.
class CSP:
    def __init__(self):
        self.s=Solver(name="g4");self.n=0;self.x={};self.h={}
        for u,v in P.edges:
            u,v=sorted((u,v))
            ids=list(range(self.n+1,self.n+25));self.n+=24
            c=CardEnc.equals(ids,1,top_id=self.n,encoding=EncType.seqcounter)
            self.n=c.nv;self.s.append_formula(c.clauses)
            self.x[u,v]=ids;self.x[v,u]=ids[::-1]
    def fresh(self):self.n+=1;return self.n
    def activate(self,v,t):
        if (v,t) in self.h:return self.h[v,t]
        a=cube(t)
        x,y,z=[self.x[v,u] for u in N[v]]
        g=self.fresh();self.h[v,t]=g
        for i in range(24):
            for j in range(24):
                if a[i,j].all():continue
                self.s.add_clause([-g,-x[i],-y[j],*[z[k] for k in np.flatnonzero(a[i,j])]])
        return g
    def solve(self,ts):
        if not self.s.solve(assumptions=[self.activate(v,t) for v,t in enumerate(ts)]):return None
        m=set(self.s.get_model())
        return tuple(sum(next(i for i,l in enumerate(self.x[v,u]) if l in m)*24**(2-j)
                         for j,u in enumerate(N[v])) for v in range(10))
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
def orb(m):
    return {sum(1<<p[u] for u in range(10) if m>>u&1) for p in aut}
csp=CSP()
assert csp.solve([bare]*10) is None
orbits=[];seen=set()
for m in range(1,1024):
    if m not in seen:
        o=orb(m);seen.update(o);orbits.append((m,len(o)))
passed=[];failed=[]
for m,n in orbits:
    ts=[intersection if m>>v&1 else bare for v in range(10)]
    w=csp.solve(ts)
    if w is None:failed.append(m)
    else:
        assert all(t>>i&1 for t,i in zip(ts,w))
        passed.append((m,n))
print("Arbitrary substitutions with one layout-independent witness: passing masks by expansion count",
      sorted(Counter({k:sum(n for m,n in passed if m.bit_count()==k) for k in range(1,11)}).items()))
print("Passing orbit reps:",passed)
print("Failed orbit reps (only a conservative filter):",failed)
# Build a small surrogate alphabet of nonbare pieces. Each intersection
# here has actual extension witnesses for EVERY member of its group.
lowkeys=[sum(24**(2-i)*R.index((a,1,d)) for i,a in enumerate(lows))
         for lows in it.product(range(2),repeat=3) if lows[0]==0 for d in (1,2)]
def key(t,depth):
    return sum(int(bool(t>>j&1))<<i for i,j in enumerate(lowkeys) if depth==2 or i%2==0)
for depth in (1,2):
    groups=defaultdict(list)
    for t in items:groups[key(t,depth)].append(t)
    inter={k:reduce(and_,ls) for k,ls in groups.items()}
    minima=[]
    for a in sorted(set(inter.values()),key=int.bit_count):
        if not any(a&b==b for b in minima):minima.append(a)
    print("Partition depth",depth,"groups",len(groups),"minimal intersections",len(minima),
          "sizes",sorted(Counter(t.bit_count() for t in minima).items()))
    if depth==1:
        print("group key / representatives / intersection size",[(k,len(groups[k]),t.bit_count()) for k,t in sorted(inter.items())])
    if len(minima)<30:
        payload=zlib.compress(b"".join(t.to_bytes(1728,"little") for t in minima),9)
        print("compressed bytes",len(payload))
        if len(payload)<2500:print("intersection payload",base64.b85encode(payload).decode())
print("seconds",round(time.monotonic()-t0,2))
```
