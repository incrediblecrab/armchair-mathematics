```python
import base64, itertools as it, time, zlib
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Five independent layout selectors, not five independently chosen group
# intersections. Exhaust nested domains and retain all boxes between stages.
# The expanded subgraph on these five sites is 2K2 + K1.
start=time.monotonic()
s=r"""c-m!HO_Src5xvi^&`%g?wHx`=0HHBRaVOAN2W87u24#9`s+_}Al6!u8-s^5qlv8_{Wj~_P-~Fic-_7>v<?nxH{`vQhEB@r}&r_N=x2JqMjhA_|h3L1Me~g>2Pea#_mp|&1H@m0d=YB|++r*>8&v@Z`{m7g7X~;bGdC_-zzF+M9VW9k+H;1R;6!8BKo_)qc#!HD0&~)na<vsEQkyE;)F~KZ_aLH@ICA<C8@QdC!=MDb<o8;^FaHF=bPotQPeH{X>9fO%R)VE-G?5~%XSpQMSusJ;A+0^#-j1!%x;3Vg;*+1irE+qB(dQ^>Fp9@SpN$KrzOf%3+KEgFV7Ca6C=oXI*9hH?MOx4Hl^3exa<BzW;1MT?uGaZ4g@l0E12r316h``l04YcGwK(M228QvZd;oFPa)|+iZ#qCfyi2HWd>jp%6P6!Q5eaEA{-1Fscctk!E5_FAr7I*8}+~aOsb&{lcVi>l3R9ubSGq5LN9z$Q~%rg|8f@m&zU{3|X?kl+Ot36+Cz+dk8Wmf#Cnc?$$G=*EWAe(oYv84&UAeEC^{LP<LVVEp)sHVafZoF~U=S$M(qq<OqF61j*M7@o_X#8h$>1kwLjUf)9-EV@L%g6C9_#Pye&u;TK2wvr08>3vLYUC)TBTTbNw<guXVWGxaGNezh!7BjOTFOn|G^tf&2sj-ojC&0|gGHT3$Wm2@U*kO~qg-+R%k%SL5woO6DFtS!3`#3yIgQQK=oMpc#>y(Yi)q2A7VK8C5+bE&{@2+2hjaSg%)|XPMe8{Ej1|JI316a62vJh+AuG#^wJfp}>#u<krANC1RcdioHf>JLq1I}0w7b7-O~@426ml%Vz3fB=k4LPXncgwE)~Ocyy~!3A{Thyk(ISNSWKX6J4e>Wq)&Th+33yXR#&WyJU?kqt072I0lq#$8Y=v;xs<0rxBmBN<eh(&lm#If}$%iV`<Zvp_H4H(596dQccQU+z-_fn)fEhVYV0+e}FJep;inEG$Dy@83ID8P}?9%K_iK-pcF4d4(;jpa60Ly5?S~!Sw^1)Z1UVHTL%_fw5o<;rY@4i|s!-2t4#L;CbQdw&AtCPV}G+2sqTovqY5f8Byti7tWfPAEwqu0VRBU?uHCgrFMylPlX%A8jyx;)8eu#^l)#*59+PExUZ)SW589T`V66A91WnC6b&0%@Cwot(uY1Yz^2Q;)u=FeM+Z59f1nFGH;!b_#V$N<XOURwXB`?>vSxE7`0!*+&Xmp@rvvUtaw{KD_L83Y}V{0}KB_uiDV!w}^j?qSvLo)QL)qP@2<9s+$AF+C@!_h9TH6zXlA0+<eoOQYnPmpe@C<5^c!K=OBv#CT48qlbJa*X|f#yS!o6Y?g@>qNtbuMEUg9(i*Op*gTo+qAvYa_<^VGu3I<%g=3|JFQ}3|73t>OJXvKC4MoBOfq>I+Trz~xCtxBU8@r4JC#l|aycmKQloAi^mTU~1No~&9i5h!J|>|F|%vc6kQYT`>|tYdHG?s|2D#&R?bbgIv4)lFy>2k%aWNms2LO=zc?lWL}F2iZl}BC*m|Y{yU6$+0h2$Y4=hZ*5_d0WqkmRJStPD@+|~HCsk(RSU|ulQAY;go`+4#Mx^2Ym@34$C!Glz9fp=mjt)=RA3Eg6XYm(S$6CVQ6Tp+xwUwLe3rKwtQH%@?VzgU7RfLu$JVGEayd0sez`NlGgiK&cS+J|42mepsT{x^7vfd&WLvtBeXwP!@5*bGGupfemqA5czS-D+33d&R1RwoQIOddOqGdrXuCzF(X7QoPb$^kHn0)7&e(2B$yc##$%zZ=dzM#TJ_(EOUHKZ^-ef*>O$RoyXva_2x&=Z3q(lWNRU=(XwwvMa`z*JKS<cR?C+nO1CDxfEP=Zo%qM!BahJHr5E&+;5Sma#1nTP$YTH^{xS$w=bh)uIV=gsdiDYfVxvtu8oSo$%;F15Z-O^j%b+5tpfA7&9?0H*FEx&eAn)2wF8t2-6T}5Miq(kSLKAiMq;#S=$<dK5NKSnE%6b1L}1JoR=dw;VeyRy@-B{?4KQS0*9)r#l8g|flrh`$#!O^Q0soRZ4g-f?p71IE>_b7Gk{TRp|Pm#O`c?}>DbELSftz`y16@S7o-iEcZ>ip=!jwSP);!huR-OH&i1g4C#jQ;fUfP>qC0ky-$lE|xn*{4X+^U$O)RsF3CyLMR{hkq4iu%h69!7(bh#XNpaUmntjWPPeQCekTgIWxW(FBt#!q)|W(idF2Kfwm7XOODpggl<@Vx~0vbMPH^!rdk40Co8Gz6|sL@MhS9sJTIU;yS+(E|Ybd!X3gW)W`geZlG0LypjHomCx?d0A+VuuuWCMbqh+W)H(yCy<TpSwm_!Ja9u4qx_R|2XaihWb{(FGpl`w@&r62m%zADexUtxF!{U5S=6leqshJ8$rP7ze=3Nytd{yzw5gvBSiEb1mH~;QQ#2)hFRa4t;fq0yy`dmA<BaaRLP{5vQL#WVD_C#@a`7{vwllvw;H*(}u%G4VYengxXtGG<ELqzHA)PBq=l&0|P9S&6{ODgHuz+>iEcj`;=zF-a8qtQwf5}l+>YRIuE|)hsdTXyCaL^CbK-(f~#wx7v%Q7q1td)@bN6X2fAIc|cH_HdwYYzHLQE~E`Nw(3eb7ZCcL?B2bKpf*<f(~d}*T9x?a1AGs<fccaTdx36ZB8lW^yO~AEXvUaj`B<L@&}_7|31ENmz^V=(+dH;aIo&58^q;;C8p2>18rHY5fW7BJ8Q=-bQS?adt>BX!s8JlRgrRjM2alR`Uhp80OA1C`4<QSIMB3?{`?ifWRhz>w-Rl<TJ#i$Vz+rX#Lo!kR9kd*L^rInZfsce$o%{OF+R-*S9eY8LxqRb?!2mjb4#@W$b)`GB<=(qjtZdB;);yxP-#HA15g!O8yI5sl!{%l=XgB%6pV88Gc3XFP7&qY_iIp62dx7BIwpD#)q*aiqZJ$Jf+#7_-)6LOJkSamSLbgzx?{hrkgFYvc4+HzD``8?7={B2#aI9Liz=lA_JdKbaoT))UX<|?M`p6J)tO%v5uPc&Ifx`t1JoNed0xCpv{~F{i>CuoQakg4Ze2w{34^HF9_hm!Vc3MttEIMo1W=t$fOmIg8Z^r7NJB6pB)8}&Et*$IGk~;+ztA4m5Y#!ejLAEM0i#go=^@F=j2l0`9wKVQOcrD*HWID71(!C~n%wWWtnNtk#or&);^h)0W>`D?K_FkG->i`<sR<A1^>os|_aZIkryUkt(6U`V1Z&4no@M9!1tJjvnd&^B4J!C{22|6VEeS`0UnIQ9e|0bGuggrNJR%XpAnFGu{&_g>NGC*&XjLos)ko>W1~UX7rYMaLEzF4*CeLSsKmlPKLNvD#)xKtNkq)oUKdb%+RSn*!"""
spec=[(g,int(m,16)) for g,m in (l.split() for l in zlib.decompress(base64.b85decode(s)).decode().splitlines())]
R=np.array(list(it.product(range(2),range(3),range(4))),dtype=np.int8)
rt=R[np.array(list(it.product(range(24),repeat=3)))]
def bits(b):return int.from_bytes(np.packbits(b.ravel(),bitorder="little").tobytes(),"little")
def cube(t):return np.unpackbits(np.frombuffer(t.to_bytes(1728,"little"),dtype=np.uint8),bitorder="little").reshape(24,24,24)
@lru_cache(None)
def path(ds):
    ok=np.ones(len(rt),bool)
    for (i,j),l in zip(it.combinations(range(3),2),ds):
        ok&=(rt[:,i,1]+rt[:,j,1]<=3+l)&(rt[:,i,2]+rt[:,j,2]<=4+l)
    return bits(ok)
@lru_cache(None)
def ax(i,a,c,d):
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
    for a,b,c in rows:t|=ax(0,*a)&ax(1,*b)&ax(2,*c)
    return t&path(tuple(dist[x][y] for x,y in it.combinations(p,2)))
items={}
for g,m in spec:
    G=nx.from_graph6_bytes(g.encode())
    for v in G:
        if m>>v&1:
            F=G.copy();p=sorted(F[v]);F.remove_node(v)
            a=cube(profile(F,p))
            for k,perm in enumerate(it.permutations(range(3))):
                items.setdefault(bits(a.transpose(perm)),(g,v,k))
T=sorted(items,key=lambda t:(ord(items[t][0][0]),t.bit_count(),items[t]))
assert len(T)==1919
bare=profile(nx.empty_graph(1),(0,0,0));B=cube(bare)
P=nx.petersen_graph();N=[sorted(P[u]) for u in range(10)]
A=[0,2,3,5,6];O=sorted(set(P)-set(A))
W=Solver(name="g4");wn=0
def new():
    global wn
    wn+=1;return wn
E={}
for u,v in P.edges:
    l=new();c=[new(),new()];d=[new(),new(),new()]
    for arr in (c,d):
        for i in range(1,len(arr)):W.add_clause([-arr[i],arr[i-1]])
    E[u,v]=(l,c,d);E[v,u]=(-l,[-x for x in c[::-1]],[-x for x in d[::-1]])
@lru_cache(None)
def forbidden(t):
    x=1-cube(t).reshape(2,3,4,2,3,4,2,3,4);y=x.copy()
    for i in (1,2,4,5,7,8):
        s=[slice(None)]*9;q=s.copy();s[i]=slice(1,None);q[i]=slice(None,-1)
        y[tuple(s)]&=1-x[tuple(q)]
    return np.argwhere(y).tolist()
@lru_cache(None)
def guard(v,t):
    g=new()
    for r in forbidden(t):
        clause=[-g]
        for i,u in enumerate(N[v]):
            l,c,d=E[v,u];a,x,y=r[3*i:3*i+3]
            clause.append(-l if a else l)
            if x:clause.append(-c[x-1])
            if y:clause.append(-d[y-1])
        W.add_clause(clause)
    return g
for v in O:W.add_clause([guard(v,bare)])
def witness(layout):
    if not W.solve(assumptions=[guard(v,T[j]) for v,j in zip(A,layout)]):return None
    m=set(W.get_model());rr=[]
    for v in range(10):
        row=[]
        for u in N[v]:
            l,c,d=E[v,u]
            row.append(12*(l in m)+4*sum(x in m for x in c)+sum(x in m for x in d))
        rr.append(tuple(row))
    assert all((T[layout[A.index(v)]] if v in A else bare)>>(576*r[0]+24*r[1]+r[2])&1 for v,r in enumerate(rr))
    return rr
sup=[int.from_bytes(b,"little") for b in np.packbits(np.vstack([cube(t).ravel() for t in T]).T,axis=1,bitorder="little")]
owners=list(it.product(*[[u for u in N[v] if u in A] for v in O]))
# Any bare vertex can lend its interface to one active site. All other
# interfaces stay fixed. Use every assignment that gives distinct boxes.
@lru_cache(None)
def flex(j,r):
    a=list(r);a[j]=slice(None)
    return tuple(23-k for k in np.flatnonzero(B[tuple(a)]))
@lru_cache(maxsize=90000)
def support(a,b,c):
    out=0
    for x,y,z in it.product(a,b,c):out|=sup[576*x+24*y+z]
    return out
def boxes(rr):
    options={}
    for v in A:
        for i,u in enumerate(N[v]):
            if u in O:options[v,i]=flex(N[u].index(v),rr[u])
    out=set()
    for oo in owners:
        owner=dict(zip(O,oo))
        box=tuple(support(*(options[v,i] if owner.get(u)==v else (rr[v][i],)
                            for i,u in enumerate(N[v]))) for v in A)
        out.add(box)
    # Room to skip locally dominated boxes, but never block an unverified one.
    return sorted(out,key=lambda q:-sum(x.bit_count() for x in q))
def fullgraph(layout):
    H=nx.Graph();port={}
    for v in range(10):
        if v in A:
            g,z,k=items[T[layout[A.index(v)]]];F=nx.from_graph6_bytes(g.encode())
            pp=sorted(F[z]);F.remove_node(z);perm=list(it.permutations(range(3)))[k]
            port.update({(v,u):(v,pp[j]) for u,j in zip(N[v],perm)})
            H.add_nodes_from((v,x) for x in F)
            H.add_edges_from(((v,x),(v,y)) for x,y in F.edges)
        else:
            H.add_node((v,0));port.update({(v,u):(v,0) for u in N[v]})
    H.add_edges_from((port[v,u],port[u,v]) for v,u in P.edges)
    return nx.convert_node_labels_to_integers(H,ordering="sorted")
def verify(layout):
    H=fullgraph(layout);cs=[]
    for u in H:
        ls=[4*u+i+1 for i in range(4)];cs.append(ls)
        cs.extend([-a,-b] for a,b in it.combinations(ls,2))
        for v,d in nx.single_source_shortest_path_length(H,u,cutoff=3).items():
            if v>u:cs.extend([-4*u-i-1,-4*v-i-1] for i,r in enumerate((1,1,2,3)) if d<=r)
    with Solver(name="m22",bootstrap_with=cs) as f:
        sat=f.solve()
    return sat,nx.to_graph6_bytes(H,header=False).decode().strip()

allboxes=set();history=[]
for bound in (8,10,12,14,16):
    n=sum(ord(items[t][0][0])-63<=bound for t in T);cap=(1<<n)-1
    S=Solver(name="g4");X=[];sn=0
    for v in A:
        ls=list(range(sn+1,sn+n+1));sn+=n;X.append(ls)
        enc=CardEnc.equals(ls,1,top_id=sn,encoding=EncType.seqcounter)
        sn=enc.nv;S.append_formula(enc.clauses)
    mem={}
    def flag(i,m):
        global sn
        if (i,m) in mem:return mem[i,m]
        sn+=1;y=sn;mem[i,m]=y
        inside=m.bit_count()
        if inside<n//3:
            h=m
            while h:
                b=h&-h;h-=b;S.add_clause([-X[i][b.bit_length()-1],y])
        else:
            h=cap^m;cl=[y]
            while h:
                b=h&-h;h-=b;cl.append(X[i][b.bit_length()-1])
            S.add_clause(cl)
        return y
    used=set()
    def block(box):
        q=tuple(a&cap for a in box)
        if 0 in q or q in used:return
        used.add(q);S.add_clause([-flag(i,m) for i,m in enumerate(q) if m!=cap])
    for q in allboxes:block(q)
    ct=0;closed=False
    while time.monotonic()-start<258:
        if not S.solve():closed=True;break
        m=set(S.get_model());layout=[next(j for j,x in enumerate(ls) if x in m) for ls in X]
        rr=witness(layout)
        if rr is None:
            print("Local UNSAT, independent full-distance SAT and graph6:",verify(layout),
                  [items[T[j]] for j in layout],flush=True)
            raise SystemExit
        if ct==0:assert verify(layout)[0]
        bb=boxes(rr)
        for q in bb:
            assert all(x>>j&1 for x,j in zip(q,layout))
        # Control clause growth. Store the best six distinct Cartesian boxes;
        # pointwise union across different ownerships would be unsound.
        for q in bb[:6]:
            allboxes.add(q);block(q)
        ct+=1
        if ct in (1000,10000):print("stage",bound,"witnesses",ct,"time",round(time.monotonic()-start,1),flush=True)
    history.append((bound,n,n**5,ct,len(used),closed))
    print("order bound, selected final-census minima, ordered tuples, witnesses, clauses blocking boxes, exhausted:",
          history[-1],flush=True)
    S.delete()
    if not closed:break
print("Mask 109 stabilizer orbit size:",
      len({tuple(sorted(p[v] for v in A)) for p in nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter()}))
print("seconds",round(time.monotonic()-start,1))
```
