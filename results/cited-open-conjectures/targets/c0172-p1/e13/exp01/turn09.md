```python
from itertools import combinations
from collections import Counter
import base64, zlib, time
import networkx as nx
from pysat.solvers import Solver

tic=time.monotonic()
catalog={
7:"c-lL4g*|L5HvkKH0=x",
8:"c-m7;eZ}nd`U5Ld*IIT-&uDG{HS-0c",
9:"c-mtW$;)DN1Q9$wuRk#AfCxd6)3aCwC-tmhWprA7gH>To>Mhnlp0j-H4q{<5*@Xm;%wuO{>RQV#Aaipim&(zm4_peoZqnR_ik{KjE*scNxs_&k{Nw=uC9E8O",
10:"c-kGwJxc;%902g{f0r*=p4s_yX2o%7NL_G-N=snZ1riqL3sJNjy+Aef5z-9A94aK9F)B*P!6F)(tSNAcqN&9O2ixuo)cGvG<(J@>tbbh$MwLBKiJ+-B?~o&A^SJl{SqOfAf`HLg8+798HL9)AiP}(co3`!Xl_ovM<F6*26y??r9UI2Q7fYQOlW_6fQYS8GI5Tg}>A54rCd5aU%k~T6;YG0hVy|dZ&W0UQuJedPBno2CG%NbOYYqzXEB6j6w%T}f1oX<;X5XQ#H_A?sgH<0JQaX;s<I*Hc9Z1z_7A&@Mgay@Im}S8)n$koH7;c>frsKR`Fsg397{I%nWm2d;bD{hjZgA568<+M_!puY3!;JOXn;ypPF{NTdr6?ND$R|-0P~@{HTHKF^?~s*~Po7X}OEG2Y;r=$V<)>Z0sAo$tm9*nll%Fuy;Drt4)Zhm+8QpprMJ*ZLZX)R7so_<|g=ESHsy}t<a~H(!#ZlKF*Z(^D55?et`2",
11:"c-l48Pi)gx90zbe*9mswP`65_lrm(8kfv2zIbE0n^Q0FOx|C&=X$pjZCOc%=U{lpGCXH=}m*7&T3#esfOLv&k4o!f1NMWEIor?0uTn1<e^@MiV0qwlg4tut@(?`F2-;3Y-J^Rs3^|V<g8Z9-k??=ElK2j3*0N=_tLJt6~Xo<ZqK*lAcmTv9*2jpE+l%QQ&@+`vk;P$7U3U$bw`IZ4xSEA=8Q*i-EE7Wo2GOt#TH*v+O1qaQBRc{)Yx{L2nRUer1DZ!Gs_{t};;bMdJ%VPC(rq>Tq{0s&Vx7EQhKL9R4zG&0qK+^nbW6V!cVH?1}u4VjVis{C15vaYH@pF4zc-f{K3PlW{x{HGoen4}pVh+!9ph6JDF})5XORUc1{K71{)tK{(>3O(3=a=!0>Nourq~iVI1!@k;`b<P)VNyLDDzPw+DYF7yOkF+4Uf|o}G8^!8l~O(B0I5|9^>V=H;?dO9)p7u;iv_bB0BTb!TnJSDgBmv*-voHEeMbB)05Qq$1A<|s8jk}j&X7*PV`e*3sslG;miEnc0!mX0bDeS);pv?#x?vO6@p>P00!Ew4k9JjDOrkFxy%FlDvh(8OP{pH(SHr#4CUrX*-+_pqe!=K7ras{91K?A2(A$TI&uoZxof!}G=`Ea%;cOkB3eN1q>Fd~mmNNHudIWiM=b*r+`S^`BL3IJ}kA?k{VUTj*DPLCkIxJM?^<A@=@aM^=VSvu4*S)(z#UVvaHb*b-CK2O%&DtGaCGRAeC_7fI?szBao!mf!6H!p%KTjUUgl*V8Q&2b;rOukw!Hdymu%xbBjCOC3cM=;>Gk8s1*^E-RaCSf1QIS`6dHZ>`2yb}%5nElozO7$Hz4AbhTlM#&rhF$k)GyLUHk1o7m6Z?0zKd}Yd1Kc#x4IjHth~{B5JPJ9_oNkrHh;x{v2Z0)8UQtiaAp;*9~k1B85u(Y|9tH3&;_0euUkW8rUvuRhh!H(XHpmnIe1*4;Q)})w4vq~N~Pg6y;zNWGVJ4olCU`fD4Hv5j*vXB4*xbnMjR-*T^)LcGeR4FHbN4>27))vH9tzEvm$I-2^h>O81D~+C;m7A8*oqj^4@NKBerV1NppXgvXvwW@@&gWQo{<NjqZbN5$!GSL+l0`&h6*Zia8mOg#R&`tqF;*n-2Hr6%6-MZJ#YkI(&p$(-NR@HZ92}&ZgZV(~?FpPPGKvlb0kC^u_qQlG`PTtK4k19!fM<Y|EB3+eCqJOTs(4)v_eKG8-=?@avYeEkXzwx2+NtLO%MrL~<Nto=e^!%`49(isfto9dhBu`M)s>28ML$Z~?4a8C=b-aCenY-X=K*g)8HW6K3HwzA;mI_&&ZdQwp_xv|f~nOEC3l;($)PaZUU+je_+B^RF>pXTne3JH*dATt|2DJ(1n1R*r^B*&&;97MMm|+)~nXJZ=7|KsE^8c{NG&t|9Z)Bz$OgJz{eZzt*|!IdqQ;pBl*#n-0jueQeHs>{J?!UK3wT;Xl*OKd11y3vZ1aAt?u9-4t@!BY;9LA5I)$!sBhTc9i7mVnjbi8e9ScxXcvBM}@^v{aBBf(M97}74^ortvv4hX>lv>)uDmemPR(?ly3!dkm?fRTX_a9n{X>nEGun{j+RjdL)<pt&&T;J5}pJKZbJ&hKwEgSRv=zi@PvXpp#U-qObS=yi#C8Go~5s!06b^GwG$MNv$Yc*mn!kDxTK#vKreD}OOsK}NLw0Qq8AlQBW~a!)+zkSFbAzuXo>EMTOSa|P2up#GT`j$L(-+g1q5AaR7>M5Pgm0OAA5pgldnzV7iBS1o2DbQmbvl;$xr6_*m;H;SJJWb?q_kngXI*X_9d5Hpi^C6{R`qcSXu"
}

def graphs(n):
    b=(n*(n-1)//2+7)//8
    raw=zlib.decompress(base64.b85decode(catalog[n]))
    assert len(raw)==b*{7:2,8:4,9:18,10:70,11:269}[n]
    for i in range(0,len(raw),b):
        key=int.from_bytes(raw[i:i+b],"little")
        g=nx.empty_graph(n)
        g.add_edges_from(e for h,e in enumerate(combinations(range(n),2)) if key>>h&1)
        yield key,g

def mr(f): return min(f[i:]+f[:i] for i in range(len(f)))
def cyc(f): return min(mr(f),mr(f[::-1]))
def emb(fs): return min(tuple(sorted(mr(f) for f in fs)),tuple(sorted(mr(f[::-1]) for f in fs)))

def places(g):
    nb=list(map(set,(g[i] for i in range(len(g)))))
    n=len(nb); v=max(range(n),key=lambda j:len(nb[j])); u=min(nb[v])
    drawn={v,u}; states={emb(((v,u),))}
    while len(drawn)<n:
        x=max(set(range(n))-drawn,key=lambda a:(len(drawn&nb[a]),len(nb[a]),-a))
        for h,b in enumerate(sorted(nb[x]&drawn)):
            ns=set()
            for fs in states:
                for j,f in enumerate(fs):
                    for i,a in enumerate(f):
                        if a!=b: continue
                        t=f[i:]+f[:i]; other=fs[:j]+fs[j+1:]
                        if not h: ns.add(emb(other+((b,x)+t,)))
                        else:
                            for q,z in enumerate(t):
                                if z==x: ns.add(emb(other+(t[:q+1],t[q:]+(b,))))
            states=ns
        drawn.add(x)
    out=set()
    for fs in states:
        for i,outer in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(f)>=3 and len(set(f))==len(f) for f in others):
                out.add((cyc(outer),tuple(sorted(map(cyc,others)))))
    return sorted(out)

def wheels(g,holes):
    n=len(g); nb=[set(g[j]) for j in g]+[set(f) for f in holes]; tris=[]
    for h,f in enumerate(holes,n):
        for i,v in enumerate(f):
            nb[v].add(h)
            tris.append((v,f[i-1],h))
    return nb,tuple(tris)

def trial(nb,ts,limit):
    n=len(nb); m=len(ts); allr=(1<<m)-1
    fm=[sum(1<<j for j in t) for t in ts]
    cs=[]
    def bit(v,q): return 3*v+q+1
    def gate(B,on):
        B=tuple(B)
        if len(B)>=3:
            # Three distinct points of F_2^2 iff NONE of x,y,x XOR y
            # is constant. These are exactly the six forbidden color pairs.
            for q in range(3):
                a=[bit(v,q) for v in B]
                cs.append([-on]+a); cs.append([-on]+[-x for x in a])
        elif len(B)==2:
            for c in range(4):
                cs.append([-on]+[(-1 if c>>q&1 else 1)*bit(v,q) for v in B for q in (0,1)])
    for v in range(n):
        a,b,c=(bit(v,j) for j in range(3))
        cs.extend(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)))
        gate(nb[v],3*n+1+v)
    for i,t in enumerate(ts): gate(t,4*n+1+i)
    cs.extend(([-bit(0,0)],[-bit(0,1)],[-bit(1,1)]))
    calls=leaves=0
    with Solver(name="g3",bootstrap_with=cs) as S:
        def query(required,hit):
            nonlocal calls
            calls+=1
            aa=[3*n+1+v for v in range(n) if not hit>>v&1]
            aa.extend(4*n+1+j for j in range(m) if required>>j&1)
            if not S.solve(assumptions=aa): return None
            model=set(x for x in S.get_model() if x>0)
            w=tuple(int(bit(v,0) in model)+2*int(bit(v,1) in model) for v in range(n))
            assert all(len({w[u] for u in nb[v]})>=min(3,len(nb[v])) for v in range(n) if not hit>>v&1)
            assert all(len({w[v] for v in ts[i]})==3 for i in range(m) if required>>i&1)
            return w
        bare=query(0,0)
        if bare is None: return "ZERO",0,calls,0
        def dfs(on,off,hit,parent=None):
            nonlocal leaves
            if calls>=limit: return "open",None
            w=query(allr^off,hit)
            if w is not None:
                leaves+=1
                return "covered",None
            undecided=allr^(off|on)
            if not undecided: return "ZERO",on
            # A bare witness identifies a useful non-rainbow triangle on which
            # to branch; the test remains exhaustive in either order.
            j=max((i for i in range(m) if undecided>>i&1),
                  key=lambda i:(len({bare[v] for v in ts[i]})<3,(fm[i]&~hit).bit_count(),-i))
            b=1<<j
            t,k=dfs(on,off|b,hit)
            if t!="covered": return t,k
            return dfs(on|b,off,hit|fm[j])
        outcome,mask=dfs(0,0,0)
    return outcome,mask,calls,leaves

def independently_zero(nb,ts,mask):
    G=list(map(set,nb))
    for i,t in enumerate(ts):
        if mask>>i&1:
            z=len(G); G.append(set(t))
            for v in t: G[v].add(z)
    with Solver(name="m22") as S:
        X=lambda v,c:4*v+1+c
        for v,ns in enumerate(G):
            S.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): S.add_clause([-X(v,a),-X(v,b)])
            for forb in combinations(range(4),min(3,len(ns))-1):
                S.add_clause([X(u,c) for u in ns for c in range(4) if c not in forb])
        assert not S.solve()
    return len(G),sum(map(len,G))//2

for n in range(7,12):
    stats=Counter(); hard=None; firstopen=None; done=0
    for key,g in graphs(n):
        ps=places(g); done+=1
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        cache={}
        for outer,bounded in ps:
            fs=tuple(f for f in bounded if len(f)>3)
            m=sum(map(len,fs))
            stats["placements"]+=1
            stats["guard masks"]+=1<<m
            if len(outer)==3:
                stats["sphere placements"]+=1
                stats["certified masks"]+=1<<m
                continue
            if fs not in cache:
                nb,ts=wheels(g,fs)
                outcome,mask,calls,leaves=trial(nb,ts,800 if n<10 else 90)
                stats["geometries solved or attempted"]+=1
                if outcome=="ZERO":
                    size=independently_zero(nb,ts,mask)
                    print("COUNTEREXAMPLE independent unrestricted map count 0",
                          "core edges",list(g.edges()),"outer",outer,"bounded",bounded,
                          "centers in hole order",fs,"then guard triangles",
                          [t for i,t in enumerate(ts) if mask>>i&1],"size",size,flush=True)
                    raise SystemExit
                if outcome=="open" and firstopen is None: firstopen=(key,outer,bounded,leaves)
                if outcome=="covered" and (hard is None or calls>hard[0]):
                    hard=(calls,leaves,key,outer,bounded)
                for p in aut:
                    sig=tuple(sorted(cyc(tuple(p[x] for x in f)) for f in fs))
                    cache[sig]=outcome,calls
            outcome,calls=cache[fs]
            stats["bare wheel passes"]+=1
            if outcome=="covered":
                stats["covered non-sphere placements"]+=1
                stats["certified masks"]+=1<<m
                stats["single uniform map"]+=int(calls==2)
            else: stats["uncertified placements"]+=1
        if time.monotonic()-tic>251: break
    print("order",n,"cores completed",done,"counts",dict(stats),
          "hardest closed (SAT calls,cover leaves,core key,outer,bounded)",hard,
          "first budget cutoff, not a zero",firstopen,"elapsed",round(time.monotonic()-tic,2),flush=True)
    if time.monotonic()-tic>251: break
```
