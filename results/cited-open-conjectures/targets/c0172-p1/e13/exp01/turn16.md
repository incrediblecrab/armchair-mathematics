```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import base64,zlib,json,time
import networkx as nx
from pysat.solvers import Solver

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
            if all(len(f) in (3,4) and len(set(f))==len(f) for f in others):
                out.add((cyc(outer),tuple(sorted(map(cyc,others)))))
    return sorted(out)

def edge(a,b):return min(a,b),max(a,b)
@lru_cache(None)
def disks(k,t):
    if k==2:return ((),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d:out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)
def build(p):
    if p[0]=="seed":return p[1],disks(4,p[1])[p[2]]
    b,g,child=p;t,d=build(child);x=4+t;a=(b-1)%4;c=(b+1)%4
    lab=lambda u:x if u==b else u
    E={edge(lab(i),lab(j)) for i,j in d}|{edge(a,x),edge(c,x),edge(b,x)}
    v=x+1
    for bit,u in ((1,a),(2,c)):
        if bit&g:E.update(edge(v,j) for j in (u,b,x));v+=1
    return v-4,tuple(sorted(E))
proof="c-n1{I|{@w3`FmeT7^DQ?3^X2+niwU54$!PYe3~2i+O{e=lH(w=O88y+8`SwzX-l)2Fq}6P`Wa-3_Zi0K@`Y<pj}eEktxuf>Euk_GIay;O-|}EdhGu(JCtS;GqoZWxK(B!DZ}loowrrW*l=+lsX}TZ9&1@OZ!M|jEJr0;rb-9CQVP~m4eoLPEGTD0`~WjmwZ#"
caps={4:list(map(build,json.loads(zlib.decompress(base64.b85decode(proof))))),
      3:[(0,()),(1,((0,3),(1,3),(2,3)))]}
assert len(caps[4])==37
X=lambda v,c:4*v+1+c
def coloring_cs(nb,check):
    cs=[]
    for v,ns in enumerate(nb):
        cs.append([X(v,c) for c in range(4)])
        cs.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
        if v in check and ns:
            for omit in combinations(range(4),min(3,len(ns))-1):
                cs.append([X(u,c) for u in ns for c in range(4) if c not in omit])
    return cs
def canonical(w):
    perm=list(dict.fromkeys((*w,0,1,2,3)))
    return tuple(perm.index(c) for c in w),perm
def msk(colors):return sum(1<<c for c in set(colors))

# Independently recover the frontier tables by SAT on the explicit disks.
# Each profile is maximal under inclusion at all corners JOINTLY.
tables={};hit={}
for k,C in caps.items():
    for idx,(t,d) in enumerate(C):
        nb=[set() for _ in range(k+t)]
        for a,b in d+tuple((i-1 if i else k-1,i) for i in range(k)):
            nb[a].add(b);nb[b].add(a)
        hit[k,idx]=sum(1<<i for i in range(k) if len(nb[i])>2)
        cs=coloring_cs(nb,range(k,k+t));z=4*len(nb);F=[]
        for i in range(k):
            seen=list(range(z+1,z+5));sat=z+5;flags=list(range(z+6,z+10));z+=9;F+=flags
            for c,y in enumerate(seen):
                cs.append([-y]+[X(v,c) for v in nb[i]])
                cs.extend([y,-X(v,c)] for v in nb[i])
            cs.extend([-sat,seen[a],seen[b]] for a,b in combinations(range(4),2))
            cs.extend([sat]+[-seen[c] for c in H] for H in combinations(range(4),3))
            for f,y in zip(flags,seen):cs.extend(([-sat,f],[-y,f],[-f,y,sat]))
        for w in sorted({canonical(u)[0] for u in product(range(4),repeat=k)}):
            profiles=[]
            with Solver(name='g3',bootstrap_with=cs) as S:
                for i,c in enumerate(w):S.add_clause([X(i,c)])
                while S.solve():
                    accepted=set(S.get_model())&set(F)
                    for x in F:
                        if x not in accepted and S.solve(assumptions=[*accepted,x]):
                            accepted.update(set(S.get_model())&set(F))
                    profiles.append(tuple(msk(c for c in range(4) if F[4*i+c] in accepted) for i in range(k)))
                    S.add_clause([x for x in F if x not in accepted])
            tables[k,idx,w]=profiles
print("independent local joint tables",len(tables),"max Pareto rows",max(map(len,tables.values())),
      "elapsed",round(time.monotonic()-tic,2),flush=True)

@lru_cache(None)
def supported(w,req,ban):
    k=len(w);cw,perm=canonical(w)
    mask=list(range(16))
    for i in range(16):mask[i]=msk(perm.index(c) for c in range(4) if i>>c&1)
    r=tuple(mask[x] for x in req)
    return sum(1<<j for j in range(len(caps[k])) if not hit[k,j]&ban and
               any(all(a&b==a for a,b in zip(r,s)) for s in tables[k,j,cw]))

def local_ch(f,d):return frozenset(edge(f[a],f[b]) for a,b in d if b<len(f))
def volume(g,fs,family):
    D={frozenset():1}
    for f in fs:
        H=Counter(local_ch(f,d) for _,d in family[len(f)])
        E=Counter()
        for c,h in H.items():
            if any(g.has_edge(*e) for e in c):continue
            for p,m in D.items():
                if not p&c:E[p|c]+=m*h
        D=E
    return sum(D.values())
finite={3:[(t,d) for t in range(7) for d in disks(3,t)],
        4:[(t,d) for t in range(6) for d in disks(4,t)]}

def run(g,fs,outer):
    n=len(g);sels=[];chs=[];z=0
    inc=[[(h,f.index(v)) for h,f in enumerate(fs) if v in f] for v in g]
    count=rect=0
    with Solver(name='m22') as M:
        for h,f in enumerate(fs):
            ch=[local_ch(f,d) for _,d in caps[len(f)]]
            xs=list(range(z+1,z+len(ch)+1));z+=len(ch)
            M.add_clause(xs)
            for x,y in combinations(xs,2):M.add_clause([-x,-y])
            for i,c in enumerate(ch):
                if any(g.has_edge(*e) for e in c):M.add_clause([-xs[i]])
                for oldX,oldC in zip(sels,chs):
                    for y,p in zip(oldX,oldC):
                        if p&c:M.add_clause([-xs[i],-y])
            sels.append(xs);chs.append(ch)
        while M.solve():
            mod=set(M.get_model());pick=[next(i for i,x in enumerate(xs) if x in mod) for xs in sels]
            nb=[set(g[v]) for v in range(n)]
            for f,i in zip(fs,pick):
                t,d=caps[len(f)][i];lab=f+tuple(range(len(nb),len(nb)+t));nb.extend(set() for _ in range(t))
                for a,b in d:
                    x,y=lab[a],lab[b];assert y not in nb[x];nb[x].add(y);nb[y].add(x)
            with Solver(name='g3',bootstrap_with=coloring_cs(nb,range(len(nb)))) as S:
                if not S.solve():
                    print("ONE-HOT UNSAT",outer,fs,"per-face extra edges",
                          [caps[len(f)][i] for f,i in zip(fs,pick)],flush=True)
                    # Exhaustive independent join using all full core words.
                    def possible(w):
                        lists=[]
                        for f,j in zip(fs,pick):
                            bw=tuple(w[v] for v in f);cw,perm=canonical(bw)
                            lm=[msk(perm[c] for c in range(4) if a>>c&1) for a in range(16)]
                            lists.append([tuple(lm[a] for a in p) for p in tables[len(f),j,cw]])
                        for rows in product(*lists):
                            orig=[msk(w[u] for u in g[v]) for v in range(n)]
                            for f,r in zip(fs,rows):
                                for v,a in zip(f,r):orig[v]|=a
                            if all(a.bit_count()>=min(3,len(nb[v])) for v,a in enumerate(orig)):return True
                        return False
                    assert not any(possible(w) for w in product(range(4),repeat=n) if w[0]==0)
                    print("independent unrestricted count 0",flush=True);raise SystemExit
                s=4*len(nb);ass=[]
                for ns in [tuple(g[v]) for v in g]+list(g.edges()):
                    if len(ns)<2:continue
                    s+=1
                    for omit in combinations(range(4),min(3,len(ns))-1):
                        S.add_clause([-s]+[X(u,c) for u in ns for c in range(4) if c not in omit])
                    if S.solve(assumptions=ass+[s]):ass.append(s)
                assert S.solve(assumptions=ass)
                mod=set(S.get_model())
                w=tuple(next(c for c in range(4) if X(v,c) in mod) for v in range(len(nb)))
                assert all(len({w[u] for u in ns})>=min(3,len(ns)) for ns in nb)
            bw=[tuple(w[v] for v in f) for f in fs]
            req=[[0]*len(f) for f in fs];bans=[0]*len(fs)
            init=[supported(a,tuple(q),0) for a,q in zip(bw,req)]
            tasks=[]
            for v in g:
                old={w[u] for u in g[v]}
                if len(old)>=3:continue
                ways=[]
                if len(old)>=min(3,len(g[v])):
                    if not inc[v]:continue
                    ways.append([(h,i,None) for h,i in inc[v]])
                for need in combinations(sorted(set(range(4))-old),3-len(old)):
                    for choice in product(inc[v],repeat=len(need)):
                        ways.append([(h,i,1<<c) for (h,i),c in zip(choice,need)])
                tasks.append(ways)
            rows=set()
            def walk(k,A):
                if k==len(tasks):rows.add(tuple(A));return
                for way in tasks[k]:
                    undo=[];B=A.copy()
                    for h,i,a in way:
                        undo.append((h,i,req[h][i],bans[h]))
                        if a is None:bans[h]|=1<<i
                        else:req[h][i]|=a
                        B[h]=supported(bw[h],tuple(req[h]),bans[h])
                        if not B[h]:break
                    else:walk(k+1,B)
                    for h,i,q,b in reversed(undo):req[h][i]=q;bans[h]=b
            walk(0,init)
            assert any(all(A[h]>>j&1 for h,j in enumerate(pick)) for A in rows)
            keep=[]
            for B in sorted(rows,key=lambda a:-sum(b.bit_count() for b in a)):
                if not any(all(b&c==b for b,c in zip(B,C)) for C in keep):
                    keep.append(B)
                    M.add_clause([x for xs,mask in zip(sels,B) for i,x in enumerate(xs) if not mask>>i&1])
            count+=1;rect+=len(keep)
    return count,rect

for n in range(7,12):
    stats=Counter();hard=None
    for key,g in graphs(n):
        ps=places(g)
        if not ps:continue
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter());groups={}
        for outer,fs in ps:
            sig=len(outer)==3,min(tuple(sorted(cyc(tuple(p[x] for x in f)) for f in fs)) for p in aut)
            if sig not in groups:groups[sig]=[outer,fs,0]
            groups[sig][2]+=1
        for outer,fs,mult in groups.values():
            if len(outer)==3:
                stats['sphere placements']+=mult
            else:
                words,rect=run(g,fs,outer)
                stats['nonsphere placements']+=mult;stats['word certificates']+=words
                stats['nonsphere representative tuples']+=mult*volume(g,fs,caps)
                stats['nonsphere finite seed tuples']+=mult*volume(g,fs,finite)
                if hard is None or words>hard[0]:hard=words,rect,key,outer,fs
            if time.monotonic()-tic>247:
                print("PARTIAL order",n,dict(stats),"hardest",hard,flush=True);raise SystemExit
    print("order",n,"all eligible tri/quad placements covered",dict(stats),"hardest",hard,
          "elapsed",round(time.monotonic()-tic,2),flush=True)
```
