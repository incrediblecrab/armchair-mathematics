```python
import base64, itertools as it, time, zlib
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from operator import and_
import networkx as nx
import numpy as np
from pysat.solvers import Solver

s=r"""c-m!HO_Src5xvi^&`%g?wHx`=0HHBRaVOAN2W87u24#9`s+_}Al6!u8-s^5qlv8_{Wj~_P-~Fic-_7>v<?nxH{`vQhEB@r}&r_N=x2JqMjhA_|h3L1Me~g>2Pea#_mp|&1H@m0d=YB|++r*>8&v@Z`{m7g7X~;bGdC_-zzF+M9VW9k+H;1R;6!8BKo_)qc#!HD0&~)na<vsEQkyE;)F~KZ_aLH@ICA<C8@QdC!=MDb<o8;^FaHF=bPotQPeH{X>9fO%R)VE-G?5~%XSpQMSusJ;A+0^#-j1!%x;3Vg;*+1irE+qB(dQ^>Fp9@SpN$KrzOf%3+KEgFV7Ca6C=oXI*9hH?MOx4Hl^3exa<BzW;1MT?uGaZ4g@l0E12r316h``l04YcGwK(M228QvZd;oFPa)|+iZ#qCfyi2HWd>jp%6P6!Q5eaEA{-1Fscctk!E5_FAr7I*8}+~aOsb&{lcVi>l3R9ubSGq5LN9z$Q~%rg|8f@m&zU{3|X?kl+Ot36+Cz+dk8Wmf#Cnc?$$G=*EWAe(oYv84&UAeEC^{LP<LVVEp)sHVafZoF~U=S$M(qq<OqF61j*M7@o_X#8h$>1kwLjUf)9-EV@L%g6C9_#Pye&u;TK2wvr08>3vLYUC)TBTTbNw<guXVWGxaGNezh!7BjOTFOn|G^tf&2sj-ojC&0|gGHT3$Wm2@U*kO~qg-+R%k%SL5woO6DFtS!3`#3yIgQQK=oMpc#>y(Yi)q2A7VK8C5+bE&{@2+2hjaSg%)|XPMe8{Ej1|JI316a62vJh+AuG#^wJfp}>#u<krANC1RcdioHf>JLq1I}0w7b7-O~@426ml%Vz3fB=k4LPXncgwE)~Ocyy~!3A{Thyk(ISNSWKX6J4e>Wq)&Th+33yXR#&WyJU?kqt072I0lq#$8Y=v;xs<0rxBmBN<eh(&lm#If}$%iV`<Zvp_H4H(596dQccQU+z-_fn)fEhVYV0+e}FJep;inEG$Dy@83ID8P}?9%K_iK-pcF4d4(;jpa60Ly5?S~!Sw^1)Z1UVHTL%_fw5o<;rY@4i|s!-2t4#L;CbQdw&AtCPV}G+2sqTovqY5f8Byti7tWfPAEwqu0VRBU?uHCgrFMylPlX%A8jyx;)8eu#^l)#*59+PExUZ)SW589T`V66A91WnC6b&0%@Cwot(uY1Yz^2Q;)u=FeM+Z59f1nFGH;!b_#V$N<XOURwXB`?>vSxE7`0!*+&Xmp@rvvUtaw{KD_L83Y}V{0}KB_uiDV!w}^j?qSvLo)QL)qP@2<9s+$AF+C@!_h9TH6zXlA0+<eoOQYnPmpe@C<5^c!K=OBv#CT48qlbJa*X|f#yS!o6Y?g@>qNtbuMEUg9(i*Op*gTo+qAvYa_<^VGu3I<%g=3|JFQ}3|73t>OJXvKC4MoBOfq>I+Trz~xCtxBU8@r4JC#l|aycmKQloAi^mTU~1No~&9i5h!J|>|F|%vc6kQYT`>|tYdHG?s|2D#&R?bbgIv4)lFy>2k%aWNms2LO=zc?lWL}F2iZl}BC*m|Y{yU6$+0h2$Y4=hZ*5_d0WqkmRJStPD@+|~HCsk(RSU|ulQAY;go`+4#Mx^2Ym@34$C!Glz9fp=mjt)=RA3Eg6XYm(S$6CVQ6Tp+xwUwLe3rKwtQH%@?VzgU7RfLu$JVGEayd0sez`NlGgiK&cS+J|42mepsT{x^7vfd&WLvtBeXwP!@5*bGGupfemqA5czS-D+33d&R1RwoQIOddOqGdrXuCzF(X7QoPb$^kHn0)7&e(2B$yc##$%zZ=dzM#TJ_(EOUHKZ^-ef*>O$RoyXva_2x&=Z3q(lWNRU=(XwwvMa`z*JKS<cR?C+nO1CDxfEP=Zo%qM!BahJHr5E&+;5Sma#1nTP$YTH^{xS$w=bh)uIV=gsdiDYfVxvtu8oSo$%;F15Z-O^j%b+5tpfA7&9?0H*FEx&eAn)2wF8t2-6T}5Miq(kSLKAiMq;#S=$<dK5NKSnE%6b1L}1JoR=dw;VeyRy@-B{?4KQS0*9)r#l8g|flrh`$#!O^Q0soRZ4g-f?p71IE>_b7Gk{TRp|Pm#O`c?}>DbELSftz`y16@S7o-iEcZ>ip=!jwSP);!huR-OH&i1g4C#jQ;fUfP>qC0ky-$lE|xn*{4X+^U$O)RsF3CyLMR{hkq4iu%h69!7(bh#XNpaUmntjWPPeQCekTgIWxW(FBt#!q)|W(idF2Kfwm7XOODpggl<@Vx~0vbMPH^!rdk40Co8Gz6|sL@MhS9sJTIU;yS+(E|Ybd!X3gW)W`geZlG0LypjHomCx?d0A+VuuuWCMbqh+W)H(yCy<TpSwm_!Ja9u4qx_R|2XaihWb{(FGpl`w@&r62m%zADexUtxF!{U5S=6leqshJ8$rP7ze=3Nytd{yzw5gvBSiEb1mH~;QQ#2)hFRa4t;fq0yy`dmA<BaaRLP{5vQL#WVD_C#@a`7{vwllvw;H*(}u%G4VYengxXtGG<ELqzHA)PBq=l&0|P9S&6{ODgHuz+>iEcj`;=zF-a8qtQwf5}l+>YRIuE|)hsdTXyCaL^CbK-(f~#wx7v%Q7q1td)@bN6X2fAIc|cH_HdwYYzHLQE~E`Nw(3eb7ZCcL?B2bKpf*<f(~d}*T9x?a1AGs<fccaTdx36ZB8lW^yO~AEXvUaj`B<L@&}_7|31ENmz^V=(+dH;aIo&58^q;;C8p2>18rHY5fW7BJ8Q=-bQS?adt>BX!s8JlRgrRjM2alR`Uhp80OA1C`4<QSIMB3?{`?ifWRhz>w-Rl<TJ#i$Vz+rX#Lo!kR9kd*L^rInZfsce$o%{OF+R-*S9eY8LxqRb?!2mjb4#@W$b)`GB<=(qjtZdB;);yxP-#HA15g!O8yI5sl!{%l=XgB%6pV88Gc3XFP7&qY_iIp62dx7BIwpD#)q*aiqZJ$Jf+#7_-)6LOJkSamSLbgzx?{hrkgFYvc4+HzD``8?7={B2#aI9Liz=lA_JdKbaoT))UX<|?M`p6J)tO%v5uPc&Ifx`t1JoNed0xCpv{~F{i>CuoQakg4Ze2w{34^HF9_hm!Vc3MttEIMo1W=t$fOmIg8Z^r7NJB6pB)8}&Et*$IGk~;+ztA4m5Y#!ejLAEM0i#go=^@F=j2l0`9wKVQOcrD*HWID71(!C~n%wWWtnNtk#or&);^h)0W>`D?K_FkG->i`<sR<A1^>os|_aZIkryUkt(6U`V1Z&4no@M9!1tJjvnd&^B4J!C{22|6VEeS`0UnIQ9e|0bGuggrNJR%XpAnFGu{&_g>NGC*&XjLos)ko>W1~UX7rYMaLEzF4*CeLSsKmlPKLNvD#)xKtNkq)oUKdb%+RSn*!"""
spec=[(g,int(m,16)) for g,m in (l.split() for l in zlib.decompress(base64.b85decode(s)).decode().splitlines())]
R=list(it.product(range(2),range(3),range(4)))
rt=np.array(list(it.product(R,repeat=3)),dtype=np.int8)
def bits(b):
    return int.from_bytes(np.packbits(b.ravel(),bitorder="little").tobytes(),"little")
def cube(n):
    return np.unpackbits(np.frombuffer(n.to_bytes(1728,"little"),dtype=np.uint8),bitorder="little").reshape(24,24,24)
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
keys=[sum(24**(2-i)*R.index((a,1,1)) for i,a in enumerate(lows)) for lows in it.product(range(2),repeat=3) if not lows[0]]
groups=defaultdict(list)
for t in items:groups[sum(((t>>j)&1)<<i for i,j in enumerate(keys))].append(t)
A=[reduce(and_,groups[k]) for k in range(16)]
print("Group sizes:",[len(groups[k]) for k in range(16)])
# Unlike the fixed-pentagon-word experiment, adapt all 15 joins to the layout.
# Encode only minimal infeasible thresholds for each of the 8 low-sign triples.
P=nx.petersen_graph();N=[sorted(P[u]) for u in range(10)]
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
W=Solver(name="g4");nv=0
def new():
    global nv
    nv+=1;return nv
E={}
for u,v in P.edges:
    a=new();c=[new(),new()];d=[new(),new(),new()]
    for ls in (c,d):
        for i in range(1,len(ls)):W.add_clause([-ls[i],ls[i-1]])
    E[u,v]=(a,c,d);E[v,u]=(-a,[-x for x in c[::-1]],[-x for x in d[::-1]])
@lru_cache(None)
def forbidden(t):
    x=1-cube(t).reshape(2,3,4,2,3,4,2,3,4)
    y=x.copy()
    for i in (1,2,4,5,7,8):
        s=[slice(None)]*9;q=s.copy();s[i]=slice(1,None);q[i]=slice(None,-1)
        assert not np.any(x[tuple(q)]>x[tuple(s)])
        y[tuple(s)]&=1-x[tuple(q)]
    return np.argwhere(y).tolist()
@lru_cache(None)
def guard(v,t):
    g=new();ee=[E[v,u] for u in N[v]]
    for r in forbidden(t):
        clause=[-g]
        for i,(l,c,d) in enumerate(ee):
            a,x,y=r[3*i:3*i+3]
            clause.append(-l if a else l)
            if x:clause.append(-c[x-1])
            if y:clause.append(-d[y-1])
        W.add_clause(clause)
    return g
def witness(ts):
    if not W.solve(assumptions=[guard(v,t) for v,t in enumerate(ts)]):return None
    m=set(W.get_model());js=[]
    for v in range(10):
        ii=0
        for u in N[v]:
            a,c,d=E[v,u]
            ii=ii*24+12*(a in m)+4*sum(l in m for l in c)+sum(l in m for l in d)
        assert ts[v]>>ii&1;js.append(ii)
    return js
assert witness([bare]*10) is None
sup=[sum(((a>>j)&1)<<i for i,a in enumerate(A)) for j in range(24**3)]
full=(1<<16)-1
def rotations(mask):
    return {sum(1<<p[u] for u in range(10) if mask>>u&1) for p in aut}
def permkey(k,pr):
    b=0
    for x in range(4):
        row=(0,x//2,x%2)
        r=[row[j]^row[pr[0]] for j in pr]
        b|=((k>>x)&1)<<(2*r[1]+r[2])
    return b
@lru_cache(None)
def permset(m,pr):
    return sum(1<<permkey(k,pr) for k in range(16) if m>>k&1)
def check(mask,deadline):
    vs=[v for v in range(10) if mask>>v&1]
    acts=[]
    for p in aut:
        if sorted(p[v] for v in vs)!=vs:continue
        acts.append([(vs.index(p[v]),tuple(N[v].index(next(u for u in N[v] if p[u]==w)) for w in N[p[v]])) for v in vs])
    S=Solver(name="g4");X=[[1+16*i+j for j in range(16)] for i in range(len(vs))]
    for ls in X:
        S.add_clause(ls)
        for a,b in it.combinations(ls,2):S.add_clause([-a,-b])
    sn=16*len(vs);mem={}
    def flag(i,m):
        nonlocal sn
        if (i,m) not in mem:
            sn+=1;mem[i,m]=sn
            ls=[X[i][j] for j in range(16) if m>>j&1]
            S.add_clause([-sn,*ls])
            for l in ls:S.add_clause([sn,-l])
        return mem[i,m]
    ct=0;bad=0;first=None
    while time.monotonic()<deadline and S.solve():
        m=set(S.get_model());which=[next(i for i,l in enumerate(ls) if l in m) for ls in X]
        ts=[bare]*10
        for v,h in zip(vs,which):ts[v]=A[h]
        w=witness(ts)
        if w is None:
            bad+=1
            if first is None:first=which
            box=[1<<h for h in which]
            if bad>=5:break
        else:
            ct+=1;box=[sup[w[v]] for v in vs]
            # Permit independent variations at a site's three interfaces by
            # eliminating the bare vertices not shared with other active sites
            # in subsequent experiments; here use the verified point box only.
        for act in acts:
            clause=[-flag(i,permset(z,pr)) for z,(i,pr) in zip(box,act) if z!=full]
            S.add_clause(clause)
    closed=not S.solve()
    S.delete()
    return ct,bad,first,closed
masks=[]
for m in range(1024):
    if m.bit_count()==5 and min(rotations(m))==m:masks.append(m)
for m in masks:
    start=time.monotonic()
    ans=check(m,min(start+32,t0+263))
    print("mask",m,"expanded",[v for v in range(10) if m>>v&1],"orbit",len(rotations(m)),
          "witnesses, failed group tuples, first failure, master exhausted:",ans,
          "seconds",round(time.monotonic()-start,2),flush=True)
print("elapsed",round(time.monotonic()-t0,2))
```
