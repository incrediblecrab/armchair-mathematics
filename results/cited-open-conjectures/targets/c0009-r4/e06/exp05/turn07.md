```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# The 280 unresolved isomorphism representatives from turn 6, grouped by (T,A).
data = """
45
00000458a 00011225a 00012225a 00012255a 0001225aa 0001255aa 00112225a 0011225aa 00122255a 0012225aa 00122555a 0012255aa 001225aaa 001255aaa 01112225a 01122255a 0112225aa 0112255aa 011225aaa 0122255aa 012255aaa
000025558 00225588a 0025588aa 0225588aa
00004588a 00001125a 00001225a 00001255a 00011125a 00011225a 00011255a 00012225a 00012255a 00012555a 00111125a 00111225a 00111255a 00112225a 00112255a 00112555a 00122225a 00122255a 00122555a 00125555a 01111225a 01112225a 01112255a 01112555a 01122225a 01122255a 01122555a 01125555a 01222255a 01222555a 01225555a
0000458aa 00001255a 00011255a 00012555a 00111255a 00112555a 00125555a 01112555a
00005558a 00002555a 00022555a 0002255aa 0002555aa 000255aaa 00222255a 00222555a 0022255aa 0022555aa 002255aaa 002555aaa 00255aaaa 02222255a 02222555a 0222255aa 0222555aa 022255aaa 022555aaa 02255aaaa 02555aaaa
00005588a 00002255a 00002555a 0000255aa 00022255a 00022555a 0002255aa 0002555aa 00222255a 00222555a 0022255aa 00225555a 0022555aa 0025555aa 02222255a 02222555a 0222255aa 02225555a 0222555aa 02255555a 0225555aa 0255555aa
0000558aa 00002555a 0000255aa 00022555a 0002555aa 00225555a 0025555aa 02255555a
000055aaa 000555aaa 005555aaa
000225588 000025558 000255558 002555558
000255588 022222558
000255888 000025558 000222558 000225558 000255558 002222558 002225558 002255558 002555558 022222558 022225558 022255558 022555558
00044588a 00011225a 00112225a 01112225a
00045888a 00001255a 00011125a 00011225a 00011255a 00012225a 00012255a 00012555a 00112225a 00112255a 00122255a 00122555a 01222255a 01222555a
0004588aa 00011255a 00012555a 00112555a
000458aaa 00012555a
00055558a 022255aaa
00055588a 00022555a 00222555a 0022255aa 02222255a 02222555a 0222255aa
000555aaa 000555aaa
00055888a 00022255a 00022555a 00222255a 00222555a 00225555a 02222255a 02222555a 02225555a 02255555a
0005588aa 00022555a 00225555a 02255555a
002255888 000255558 002555558
002558888 000225558 000255558 002222558 002225558 002255558 002555558 022222558 022225558 022255558 022555558
00555888a 00222555a 02222555a
00558888a 00022555a 00222255a 00222555a 00225555a 02222255a 02222555a 02225555a 02255555a
0055888aa 00225555a 02255555a
022255888 000255558 002555558
022558888 000255558 002555558
025588888 000255558 002225558 002255558
05558888a 02222555a
05588888a 00222555a 00225555a 02222555a 02225555a
0558888aa 00225555a 02255555a
7
0000018ee 0000116ee 0001116ee 0001166ee 000116eee 0011116ee 0011166ee 001116eee 00116eeee 011116eee
000001cee 000012eee 000112eee 000122eee 00012eeee 001112eee 001122eee 00112eeee 00122eeee 011112eee 011122eee 01112eeee
0000118ee 0000116ee 0001166ee 000116eee 0011666ee 001166eee 00116eeee 0116666ee 011666eee 01166eeee
000011cee 000012eee 000112eee 000122eee 00012eeee 00112eeee
000011eee 00111eeee
000018eee 000016eee 0001166ee 000116eee 0011166ee 001116eee 0111166ee 011116eee
00001ccee 000012eee 000112eee 001112eee 011112eee
00001ceee 001112eee 011112eee
000111cee 000012eee 000122eee
000111eee 00011eeee
000118eee 000016eee
00011eeee 00011eeee
9
00000255d 00022addd 0002aaddd 00222addd 0022aaddd 0022adddd 002aadddd 02222addd
0000025dd 00022addd 00222addd
0
00000acff 000035fff 00035ffff
00000ceff 000013fff 000113fff
00000deff 00012ffff
00008cfff 0000377ff 000037fff
00008eeff 0000177ff 000017fff
00008efff 000017fff
0000cceff 000013fff
0000ccfff 000033fff 00003ffff
0000eeeff 00011ffff
"""
families=[]
V=range(22)
edges=list(combinations(V,2))
for line in data.strip().splitlines():
    a,*ds=line.split()
    if not ds:
        U=int(a)
        continue
    fs=[]
    for d in ds:
        m=list(map(lambda c:int(c,16),a+d))
        assert len(m)==18
        T={p for h,p in enumerate(combinations(range(4),2)) if U>>h&1}
        B=[0]*22
        for i,j in edges:
            if ((i-18,j-18) in T if i>=18 else
                bool(m[i] & (1<<(j-18))) if j>=18 else i<9<=j and not(m[i]&m[j])):
                B[i]|=1<<j; B[j]|=1<<i
        e=sum(x.bit_count() for x in B)//2
        fs.append(((U,a,d),B,e))
    # Small incremental batches retain useful learned clauses without too many optional edges.
    families.extend(fs[i:i+4] for i in range(0,len(fs),4))
allcases={key:e for fs in families for key,B,e in fs}
assert Counter(allcases.values())=={91:207,92:73}, Counter(allcases.values())

def nonets(red):
    def rec(S,q):
        need=9-len(q)
        if not need:
            yield q
        else:
            while S.bit_count()>=need:
                bit=S&-S; i=bit.bit_length()-1; S^=bit
                yield from rec(S&red[i],q+(i,))
    return rec((1<<22)-1,())

def test_family(fs,budget,strong):
    clauses=[]
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def card(method,lits,k):
        nonlocal nv
        c=method(lits,bound=k,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,c.nv)
        return c.clauses
    lt=[[0]*22 for _ in V]
    for i,j in edges:
        lt[i][j]=var();lt[j][i]=-lt[i][j]
    add=clauses.append
    for i,j,k in combinations(V,3):
        add([-lt[i][j],-lt[j][k],lt[i][k]])
        add([lt[i][j],lt[j][k],-lt[i][k]])
    selectors=[var() for _ in fs]
    add(selectors)
    for x,y in combinations(selectors,2):add([-x,-y])

    H={}; guard={}
    for i,j in edges:
        vals=[not(B[i]>>j&1) for _,B,_ in fs]
        if not any(vals):continue
        g=[]
        if not all(vals):
            v=var();g=[-v]
            for z,t in zip(selectors,vals):add([-z,v if t else -v])
        for u,w in ((i,j),(j,i)):
            guard[u,w]=g
            H[u,w]=[var() for _ in range(7)] # lengths 3..9; length 10 forbidden
            h=H[u,w]
            for s,t in zip(h,h[1:]):add([-t,s])
            if g:add([-h[0],-g[0]])
    for (u,v),h in H.items():
        for w in V:
            if u==w or (v,w) not in H:continue
            t=H[v,w]
            for a,b in ((u,v),(v,u)):
                c=guard[u,v]+[-lt[a][w],-lt[w][b]]
                add(c+guard[v,w]+[h[0]])
                for i in range(6):add(c+[-t[i],h[i+1]])
                add(c+[-t[6]])

    # Cache clauses shared by every graph to which the same local condition applies.
    local=defaultdict(set)
    threshold={}
    def four(lits):
        k=tuple(sorted(lits))
        if k not in threshold:
            z=var();threshold[k]=z
            for c in card(CardEnc.atleast,k,4):add([-z]+c)
        return threshold[k]
    single={}
    for sel,(key,B,e) in zip(selectors,fs):
        def cond(c):local[tuple(c)].add(sel)
        red=[((1<<22)-1)^b^(1<<i) for i,b in enumerate(B)]
        tw=defaultdict(list)
        for i in V:tw[B[i]].append(i)
        for c in tw.values():
            for i,j in zip(c,c[1:]):cond([lt[i][j]])
        mid=[c[len(c)//2] for c in tw.values() if len(c)%2]
        if len(mid)>=2:cond([lt[mid[0]][mid[1]]])

        # Below four earlier red neighbors, an earlier blue neighbor wastes a
        # column slot; dually on the right it wastes a row slot. If the short
        # side is near the opposite extreme this deficit cannot occur (red degree >=12).
        # Distinct signed vertices waste distinct slots in the same peeling.
        exc=[]
        for i in V:
            for side in (1,-1):
                f=four([side*lt[j][i] for j in V if red[i]>>j&1])
                z=var() if e==92 else None
                if z:exc.append(z)
                for j in V:
                    if B[i]>>j&1:cond([-side*lt[j][i],f]+([z] if z else []))
        if exc:
            for c in card(CardEnc.atmost,exc,1):add([-sel]+c)
        for Q in nonets(red):
            mask=sum(1<<j for j in Q)
            for x in V:
                if mask>>x&1:continue
                good=[j for j in Q if B[x]>>j&1]
                assert good
                for q in Q:
                    if red[x]>>q&1:
                        cond([lt[y][x] for y in Q]+[lt[q][y] for y in good])
                        cond([lt[x][y] for y in Q]+[lt[y][q] for y in good])
                if strong and len(good)==1:
                    y=good[0]; others=[v for v in Q if v!=y]
                    # The only blue edge must have ranks summing to 9, i.e.
                    # exactly eight of these 16 order literals are true.
                    ls=tuple(sorted([lt[v][x] for v in others]+[lt[v][y] for v in others]))
                    if ls not in single:
                        f=var();single[ls]=f
                        for c in card(CardEnc.equals,ls,8):add([-f]+c)
                    cond([single[ls]])
    for c,ss in local.items():
        if len(ss)==len(fs):add(list(c))
        else:
            for s in ss:add([-s,*c])
    results=[]
    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        for sel,(key,B,e) in zip(selectors,fs):
            if monotonic()>deadline:break
            solver.conf_budget(budget)
            z=solver.solve_limited(assumptions=[sel])
            results.append((key,z))
            if z is True:
                model=set(solver.get_model())
                w=sorted(V,key=lambda i:sum(lt[j][i] in model for j in V if i!=j))
                p=(0,9,1,8,2,7,3,6,4,5)
                def cnt(q):
                    return sum(not any(B[J[i]]>>J[j]&1 for i,j in zip(q,q[1:]))
                               for J in combinations(w,10))
                c=(cnt(p),cnt(tuple(9-i for i in p)),
                   sum((B[i]>>j)&(B[i]>>k)&(B[j]>>k)&1 for i,j,k in combinations(w,3)))
                print("ORDER",key,w,"certificate",c,flush=True)
                assert c==(0,0,0)
                raise SystemExit
    return results

start=monotonic(); deadline=start+283
remaining=set(allcases)
for budget,strong in ((18000,False),(65000,True),(250000,True)):
    if not remaining or monotonic()>deadline:break
    hist=Counter()
    for fs in families:
        if monotonic()>deadline:break
        fs=[g for g in fs if g[0] in remaining]
        if not fs:continue
        for key,z in test_family(fs,budget,strong):
            hist[allcases[key],str(z)]+=1
            if z is False:remaining.remove(key)
    print("budget",budget,"results",sorted(hist.items()),"elapsed",round(monotonic()-start,2),flush=True)
print("remaining",len(remaining),sorted(Counter(allcases[k] for k in remaining).items()),flush=True)
print("remaining mask profiles",sorted(remaining),flush=True)
```
