```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import base64,zlib,time
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

tic=time.monotonic()
cat={
7:"c-lL4g*|L5HvkKH0=x",
8:"c-m7;eZ}nd`U5Ld*IIT-&uDG{HS-0c",
9:"c-mtW$;)DN1Q9$wuRk#AfCxd6)3aCwC-tmhWprA7gH>To>Mhnlp0j-H4q{<5*@Xm;%wuO{>RQV#Aaipim&(zm4_peoZqnR_ik{KjE*scNxs_&k{Nw=uC9E8O",
10:"c-kGwJxc;%902g{f0r*=p4s_yX2o%7NL_G-N=snZ1riqL3sJNjy+Aef5z-9A94aK9F)B*P!6F)(tSNAcqN&9O2ixuo)cGvG<(J@>tbbh$MwLBKiJ+-B?~o&A^SJl{SqOfAf`HLg8+798HL9)AiP}(co3`!Xl_ovM<F6*26y??r9UI2Q7fYQOlW_6fQYS8GI5Tg}>A54rCd5aU%k~T6;YG0hVy|dZ&W0UQuJedPBno2CG%NbOYYqzXEB6j6w%T}f1oX<;X5XQ#H_A?sgH<0JQaX;s<I*Hc9Z1z_7A&@Mgay@Im}S8)n$koH7;c>frsKR`Fsg397{I%nWm2d;bD{hjZgA568<+M_!puY3!;JOXn;ypPF{NTdr6?ND$R|-0P~@{HTHKF^?~s*~Po7X}OEG2Y;r=$V<)>Z0sAo$tm9*nll%Fuy;Drt4)Zhm+8QpprMJ*ZLZX)R7so_<|g=ESHsy}t<a~H(!#ZlKF*Z(^D55?et`2",
11:"c-l48Pi)gx90zbe*9mswP`65_lrm(8kfv2zIbE0n^Q0FOx|C&=X$pjZCOc%=U{lpGCXH=}m*7&T3#esfOLv&k4o!f1NMWEIor?0uTn1<e^@MiV0qwlg4tut@(?`F2-;3Y-J^Rs3^|V<g8Z9-k??=ElK2j3*0N=_tLJt6~Xo<ZqK*lAcmTv9*2jpE+l%QQ&@+`vk;P$7U3U$bw`IZ4xSEA=8Q*i-EE7Wo2GOt#TH*v+O1qaQBRc{)Yx{L2nRUer1DZ!Gs_{t};;bMdJ%VPC(rq>Tq{0s&Vx7EQhKL9R4zG&0qK+^nbW6V!cVH?1}u4VjVis{C15vaYH@pF4zc-f{K3PlW{x{HGoen4}pVh+!9ph6JDF})5XORUc1{K71{)tK{(>3O(3=a=!0>Nourq~iVI1!@k;`b<P)VNyLDDzPw+DYF7yOkF+4Uf|o}G8^!8l~O(B0I5|9^>V=H;?dO9)p7u;iv_bB0BTb!TnJSDgBmv*-voHEeMbB)05Qq$1A<|s8jk}j&X7*PV`e*3sslG;miEnc0!mX0bDeS);pv?#x?vO6@p>P00!Ew4k9JjDOrkFxy%FlDvh(8OP{pH(SHr#4CUrX*-+_pqe!=K7ras{91K?A2(A$TI&uoZxof!}G=`Ea%;cOkB3eN1q>Fd~mmNNHudIWiM=b*r+`S^`BL3IJ}kA?k{VUTj*DPLCkIxJM?^<A@=@aM^=VSvu4*S)(z#UVvaHb*b-CK2O%&DtGaCGRAeC_7fI?szBao!mf!6H!p%KTjUUgl*V8Q&2b;rOukw!Hdymu%xbBjCOC3cM=;>Gk8s1*^E-RaCSf1QIS`6dHZ>`2yb}%5nElozO7$Hz4AbhTlM#&rhF$k)GyLUHk1o7m6Z?0zKd}Yd1Kc#x4IjHth~{B5JPJ9_oNkrHh;x{v2Z0)8UQtiaAp;*9~k1B85u(Y|9tH3&;_0euUkW8rUvuRhh!H(XHpmnIe1*4;Q)})w4vq~N~Pg6y;zNWGVJ4olCU`fD4Hv5j*vXB4*xbnMjR-*T^)LcGeR4FHbN4>27))vH9tzEvm$I-2^h>O81D~+C;m7A8*oqj^4@NKBerV1NppXgvXvwW@@&gWQo{<NjqZbN5$!GSL+l0`&h6*Zia8mOg#R&`tqF;*n-2Hr6%6-MZJ#YkI(&p$(-NR@HZ92}&ZgZV(~?FpPPGKvlb0kC^u_qQlG`PTtK4k19!fM<Y|EB3+eCqJOTs(4)v_eKG8-=?@avYeEkXzwx2+NtLO%MrL~<Nto=e^!%`49(isfto9dhBu`M)s>28ML$Z~?4a8C=b-aCenY-X=K*g)8HW6K3HwzA;mI_&&ZdQwp_xv|f~nOEC3l;($)PaZUU+je_+B^RF>pXTne3JH*dATt|2DJ(1n1R*r^B*&&;97MMm|+)~nXJZ=7|KsE^8c{NG&t|9Z)Bz$OgJz{eZzt*|!IdqQ;pBl*#n-0jueQeHs>{J?!UK3wT;Xl*OKd11y3vZ1aAt?u9-4t@!BY;9LA5I)$!sBhTc9i7mVnjbi8e9ScxXcvBM}@^v{aBBf(M97}74^ortvv4hX>lv>)uDmemPR(?ly3!dkm?fRTX_a9n{X>nEGun{j+RjdL)<pt&&T;J5}pJKZbJ&hKwEgSRv=zi@PvXpp#U-qObS=yi#C8Go~5s!06b^GwG$MNv$Yc*mn!kDxTK#vKreD}OOsK}NLw0Qq8AlQBW~a!)+zkSFbAzuXo>EMTOSa|P2up#GT`j$L(-+g1q5AaR7>M5Pgm0OAA5pgldnzV7iBS1o2DbQmbvl;$xr6_*m;H;SJJWb?q_kngXI*X_9d5Hpi^C6{R`qcSXu"
}
def graphs(n):
    w=(n*(n-1)//2+7)//8;raw=zlib.decompress(base64.b85decode(cat[n]))
    for off in range(0,len(raw),w):
        key=int.from_bytes(raw[off:off+w],"little")
        g=nx.empty_graph(n)
        g.add_edges_from(e for h,e in enumerate(combinations(range(n),2)) if key>>h&1)
        yield key,g

def mr(f):return min(f[i:]+f[:i] for i in range(len(f)))
def cyc(f):return min(mr(f),mr(f[::-1]))
def emb(fs):return min(tuple(sorted(mr(f) for f in fs)),tuple(sorted(mr(f[::-1]) for f in fs)))
def places(g):
    nb=[set(g[j]) for j in g];n=len(nb)
    v=max(range(n),key=lambda j:len(nb[j]));u=min(nb[v])
    drawn={v,u};states={emb(((v,u),))}
    while len(drawn)<n:
        x=max(set(range(n))-drawn,key=lambda a:(len(drawn&nb[a]),len(nb[a]),-a))
        for h,b in enumerate(sorted(nb[x]&drawn)):
            ns=set()
            for fs in states:
                for j,f in enumerate(fs):
                    for i,a in enumerate(f):
                        if a!=b:continue
                        t=f[i:]+f[:i]; other=fs[:j]+fs[j+1:]
                        if not h:ns.add(emb(other+((b,x)+t,)))
                        else:
                            for q,z in enumerate(t):
                                if z==x:ns.add(emb(other+(t[:q+1],t[q:]+(b,))))
            states=ns
        drawn.add(x)
    out=set()
    for fs in states:
        for i,outer in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(f)>=3 and len(set(f))==len(f) for f in others):
                out.add((cyc(outer),tuple(sorted(map(cyc,others)))))
    return sorted(out)

def edge(a,b):return min(a,b),max(a,b)
def diagonals(k):return [(i,j) for i,j in combinations(range(k),2) if 1<j-i<k-1]

def volume(g,fs):
    # Independent counting by dissecting at the consecutive spokes of the
    # unique center. Only chords shared with other faces need explicit IDs.
    cand=Counter(edge(f[i],f[j]) for f in fs for i,j in diagonals(len(f)))
    ci={e:1<<h for h,e in enumerate(e for e,m in cand.items() if m>1)}
    D={0:(1,1)}
    for f in fs:
        k=len(f); H=Counter()
        def ch(i,j):
            if (j-i)%k in (1,k-1):return 0
            e=edge(f[i],f[j])
            return -1 if g.has_edge(*e) else ci.get(e,0)
        @lru_cache(None)
        def poly(arc):
            if len(arc)==2:return Counter({0:1})
            m=ch(arc[0],arc[-1]);out=Counter()
            if m<0:return out
            for j in range(1,len(arc)-1):
                for a,p in poly(arc[:j+1]).items():
                    for b,q in poly(arc[j:]).items():out[a|b|m]+=p*q
            return out
        for c,num in poly(tuple(range(k))).items():H[c,0]+=num
        if k>3:
            for d in range(3,k+1):
                for spokes in combinations(range(k),d):
                    R=Counter({0:1})
                    for i,a in enumerate(spokes):
                        b=spokes[(i+1)%d]
                        P=poly(tuple((a+j)%k for j in range((b-a)%k+1)))
                        E=Counter()
                        for c,num in R.items():
                            for e,v in P.items():E[c|e]+=num*v
                        R=E
                    for c,num in R.items():H[c,1]+=num
        E={}
        for p,(bare,guard) in D.items():
            for (c,t),num in H.items():
                if p&c:continue
                a,b=E.get(p|c,(0,0))
                E[p|c]=a+bare*num,b+(guard*num<<(k-2+2*t))
        D=E
    return tuple(map(sum,zip(*D.values())))

def search(g,fs,outer,cutoff):
    n=len(g);pool=IDPool();P=pool.id
    orig=[set(g[v]) for v in range(n)];opt=[[] for _ in orig]
    centers={};dup={};es=[];tri={};geom=[]
    M=Solver(name="g3")
    true=P();M.add_clause([true])
    def insert(x,y,e):
        opt[x].append((y,e));opt[y].append((x,e));es.append((x,y,e))
    def card(xs,k,on):
        cs=CardEnc.equals(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses
        for cl in cs:M.add_clause([-on]+cl)
    for h,f in enumerate(fs):
        k=len(f)
        if k==3:
            z=P();tri[z]=f;geom.append((f,None,{},{}));continue
        v=len(orig);orig.append(set());opt.append([])
        active=P();centers[v]=active;ch={};sp={i:P() for i in range(k)}
        for i,s in sp.items():
            M.add_clause([-s,active]);insert(v,f[i],s)
        for i,j in diagonals(k):
            e=edge(f[i],f[j]);x=ch[i,j]=P()
            if g.has_edge(*e):M.add_clause([-x])
            for y in dup.get(e,[]):M.add_clause([-x,-y])
            dup.setdefault(e,[]).append(x);insert(*e,x)
            for a in range(i+1,j):
                for b in list(range(i))+list(range(j+1,k)):M.add_clause([-x,-sp[a],-sp[b]])
        for (i,j),(a,b) in combinations(ch,2):
            if i<a<j<b or a<i<b<j:M.add_clause([-ch[i,j],-ch[a,b]])
        for cl in CardEnc.atleast(list(sp.values()),bound=3,vpool=pool,encoding=EncType.seqcounter).clauses:
            M.add_clause([-active]+cl)
        allx=list(ch.values())+list(sp.values())
        card(allx,k,active);card(allx,k-3,-active)
        for t in combinations(range(k),3):
            z=P();tri[z]=tuple(f[i] for i in t)
            for a,b in combinations(t,2):
                if (a,b) in ch:M.add_clause([-z,ch[a,b]])
            M.add_clause([-z,-active]+[sp[i] for i in range(k) if i not in t])
        for a,b in combinations(range(k),2):
            z=P();tri[z]=(v,f[a],f[b]);M.add_clause([-z,sp[a]]);M.add_clause([-z,sp[b]])
            if (a,b) in ch:M.add_clause([-z,ch[a,b]])
        geom.append((f,v,ch,sp))
    N=len(orig);incident=[[z for z,t in tri.items() if v in t] for v in range(N)]
    def actual(mod):
        nb=[s.copy() for s in orig]
        for x,y,e in es:
            if e in mod:
                assert y not in nb[x]
                nb[x].add(y);nb[y].add(x)
        faces=[]
        for f,v,ch,sp in geom:
            if v is None:faces.append(f);continue
            k=len(f)
            SS={i for i in sp if sp[i] in mod}
            onedge=lambda i,j: (i,j) not in ch or ch[i,j] in mod
            T=[tuple(f[i] for i in t) for t in combinations(range(k),3)
               if all(onedge(a,b) for a,b in combinations(t,2)) and (not SS or SS!=set(t))]
            T.extend((v,f[i],f[j]) for i,j in combinations(sorted(SS),2) if onedge(i,j))
            assert len(T)==k-2+2*bool(SS)
            faces.extend(T)
        return nb,faces
    def witness(nb,on):
        V=list(range(N))
        with Solver(name='m22') as S:
            X=lambda v,q:3*v+q+1
            for v in V:
                a,b,c=(X(v,j) for j in range(3))
                S.append_formula(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)))
            def gate(ns,act=[]):
                if len(ns)>=3:
                    for q in range(3):
                        a=[X(v,q) for v in ns]
                        S.add_clause(act+a);S.add_clause(act+[-x for x in a])
                elif len(ns)==2:
                    for c in range(4):
                        S.add_clause(act+[(-1 if c>>q&1 else 1)*X(v,q) for v in ns for q in (0,1)])
            covered={v for z in on for v in tri[z]}
            for v in V:
                if v not in covered:gate(nb[v])
            for z in on:gate(tri[z])
            S.add_clause([-X(0,0)]);S.add_clause([-X(0,1)]);S.add_clause([-X(1,1)])
            if not S.solve():return None
            guards=[];s=3*N
            for ns in orig:
                if len(ns)>=2:
                    s+=1;gate(ns,[-s]);guards.append(s)
            for a,b in sorted({edge(a,b) for f in fs for a,b in zip(f,f[1:]+f[:1])}):
                s+=1;gate((a,b),[-s]);guards.append(s)
            for f,v,ch,sp in geom:
                if v is not None:
                    for j in f:
                        s+=1;gate((v,j),[-s]);guards.append(s)
            ass=[]
            for x in guards:
                if S.solve(assumptions=ass+[x]):ass.append(x)
            assert S.solve(assumptions=ass)
            m=set(S.get_model())
            return tuple(int(X(v,0) in m)+2*int(X(v,1) in m) for v in V)
    used=0
    while M.solve():
        if used>=cutoff:
            M.delete();return None
        mod=set(M.get_model());nb,FT=actual(mod);on=[z for z in tri if z in mod]
        assert all(frozenset(tri[z]) in set(map(frozenset,FT)) for z in on)
        w=witness(nb,on)
        if w is None:
            G=[s.copy() for s in nb]
            for z in on:
                v=len(G);G.append(set(tri[z]))
                for u in tri[z]:G[u].add(v)
            with Solver(name='g3') as S:
                X=lambda v,c:4*v+c+1
                for v,ns in enumerate(G):
                    S.add_clause([X(v,c) for c in range(4)])
                    for a,b in combinations(range(4),2):S.add_clause([-X(v,a),-X(v,b)])
                    if ns:
                        for omit in combinations(range(4),min(3,len(ns))-1):
                            S.add_clause([X(u,c) for u in ns for c in range(4) if c not in omit])
                assert not S.solve()
            print("ZERO unrestricted maps; omit unused isolated center slots. Outer",outer,
                  "skeleton triangles",FT,"guard these",[tri[z] for z in on],flush=True)
            raise SystemExit
        # The next model must falsify this particular joint word. A hit
        # rainbow guard repairs all its corners with one common missing color.
        bad=[z for z,t in tri.items() if len({w[v] for v in t})<3]
        for v in range(N):
            old={w[u] for u in orig[v]}
            if len(old)>=3 or (len(orig[v])<2 and v not in centers):continue
            for d in (2,3):
                if len(old)>=d:continue
                for forb in combinations(range(4),d-1):
                    if not old.issubset(forb):continue
                    y=P();bad.append(y)
                    for z in incident[v]:M.add_clause([-y,-z])
                    if v in centers:M.add_clause([-y,centers[v]])
                    elif len(orig[v])<d:M.add_clause([-y]+[e for _,e in opt[v]])
                    for u,e in opt[v]:
                        if w[u] not in forb:M.add_clause([-y,-e])
        M.add_clause(bad);used+=1
    M.delete();return used

# Finite layer: every bounded nontriangle gets ANY disk with 0 or 1
# interior vertex; independently guard any subset of all resulting triangles.
# The same certificates then cover arbitrary further stacked substitutions.
for n in range(7,12):
    stats=Counter();hard=None;firstopen=None;done=0
    for key,g in graphs(n):
        ps=places(g);aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        groups={}
        for outer,fs in ps:
            sig=len(outer)==3,min(tuple(sorted(cyc(tuple(p[x] for x in f)) for f in fs)) for p in aut)
            if sig not in groups:groups[sig]=[outer,fs,0]
            groups[sig][2]+=1
        for outer,fs,mult in groups.values():
            bare,guard=volume(g,fs)
            if len(outer)==3:u=0
            else:u=search(g,fs,outer,160 if n<=9 else 45)
            stats["placements"]+=mult
            stats["legal skeletons"]+=mult*bare
            stats["guard masks"]+=mult*guard
            if u is None:
                stats["uncertified placements"]+=mult
                stats["uncertified masks"]+=mult*guard
                if firstopen is None:firstopen=key,outer,fs
            else:
                stats["certified masks"]+=mult*guard
                if len(outer)!=3:stats["certified nonsphere masks"]+=mult*guard
                if hard is None or u>hard[0]:hard=u,key,outer,fs
        done+=1
        if time.monotonic()-tic>247:break
    print("order",n,"cores completed",done,dict(stats),"largest word cover",hard,
          "first budget cutoff (not a zero)",firstopen,"elapsed",round(time.monotonic()-tic,2),flush=True)
    if time.monotonic()-tic>247:break
```
