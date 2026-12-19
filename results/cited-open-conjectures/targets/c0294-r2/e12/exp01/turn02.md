```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="fivepartite-r11-"))
src = r'''
from itertools import combinations, permutations
from functools import lru_cache
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

ROOT = Path(__file__).parent
V = range(15)

# For |A|=3 or 4, the outdegree capacity is at most C(|A|,2)+2|A|,
# respectively 9 or 14. Equality is necessary with all three exceptions
# in A. All A->R edges exist, all A colors differ, and every exception
# has outdegree 3. For |A|=4 the ordinary vertex needs all 3 internal
# outedges. Thus in BOTH cases the exceptions form a triangle E with
# exactly the same two external outneighbors R. Reversal was allowed.
def shapes(n, lo=3):
    if not n:
        yield ()
    for k in range(lo,n+1):
        for rest in shapes(n-k,k):
            yield (k,)+rest

@lru_cache(None)
def necklaces(n):
    ans = set()
    for a in range(min(n,3)+1):
        for E in combinations(range(n),a):
            for b in range(min(2,n-a)+1):
                for R in combinations([i for i in range(n) if i not in E],b):
                    w = tuple(2 if i in E else 1 if i in R else 0 for i in range(n))
                    if any((w[i],w[(i+1)%n]) in ((2,0),(1,2)) for i in range(n)):
                        continue
                    if w == max(w[i:]+w[:i] for i in range(n)):
                        ans.add((a,b,w))
    return sorted(ans)

def layouts(shape, E=3, R=2, previous=None):
    if not shape:
        if E==R==0:
            yield ()
        return
    n = shape[0]
    for a,b,w in necklaces(n):
        if a>E or b>R or (previous is not None and w>previous):
            continue
        prev = w if len(shape)>1 and n==shape[1] else None
        for tail in layouts(shape[1:],E-a,R-b,prev):
            yield w+tail

def lens(s):
    used = set()
    sizes = []
    for i in V:
        if i not in used:
            u,n = i,0
            while u not in used:
                used.add(u)
                n += 1
                u = s[u]
            sizes.append(n)
    return tuple(sorted(sizes,reverse=True))

def formula(shape):
    pool = IDPool()
    C = []
    def card(method, lits, bound):
        C.extend(method(lits=lits,bound=bound,vpool=pool,encoding=EncType.seqcounter).clauses)
    def arc(u,v):
        assert u!=v
        return pool.id(('arc',u,v))
    def eq(u,v):
        return pool.id(('same',min(u,v),max(u,v)))
    e = [pool.id(('E',i)) for i in V]
    r = [pool.id(('R',i)) for i in V]
    choices = list(layouts(shape))
    tags = []
    for w in choices:
        t = pool.id(('layout',w))
        tags.append(t)
        for i,k in enumerate(w):
            C.extend(([-t,e[i] if k==2 else -e[i]],[-t,r[i] if k==1 else -r[i]]))
    C.append(tags)
    for u,v in combinations(V,2):
        a,b,h = arc(u,v),arc(v,u),eq(u,v)
        C.extend(([a,b,h],[-a,-b],[-a,-h],[-b,-h],[-e[u],-e[v],-h]))
        for i,j,z in ((u,v,a),(v,u,b)):
            C.extend(([-e[i],-r[j],z],[-e[i],e[j],r[j],-z]))
    for i,j,k in combinations(V,3):
        a,b,d = eq(i,j),eq(j,k),eq(i,k)
        C.extend(([-a,-b,d],[-a,-d,b],[-b,-d,a]))
    for i in V:
        # Exactly two same-class partners; transitivity gives five triples.
        card(CardEnc.equals,[eq(i,j) for j in V if i!=j],2)
        f = pool.id(('copyE',i))
        C.extend(([-e[i],f],[-f,e[i]]))
        for L in ([arc(i,j) for j in V if i!=j],[arc(j,i) for j in V if i!=j]):
            card(CardEnc.atleast,L+[e[i],f],5)
    s = []
    for n in shape:
        h = len(s)
        s.extend([h+(i+1)%n for i in range(n)])
    for i in V:
        C.append([arc(i,s[i])])
    old = lens(s)
    counts = []
    for k in (2,3,4):
        count = 0
        moves = [p for p in permutations(range(k)) if all(i!=j for i,j in enumerate(p))]
        for T in combinations(V,k):
            for p in moves:
                targets = [s[T[j]] for j in p]
                if any(i==j for i,j in zip(T,targets)):
                    continue
                q = s.copy()
                for i,j in zip(T,targets):
                    q[i] = j
                new = lens(q)
                if new[-1]<3 or not (len(new)<len(old) or (len(new)==len(old) and new>old)):
                    continue
                C.append([-arc(i,j) for i,j in zip(T,targets)])
                count += 1
        counts.append(count)
    return C,pool,arc,len(choices),counts

def hamilton(out):
    @lru_cache(None)
    def go(last,rem):
        if not rem:
            return () if out[last]&1 else None
        avail = out[last]&rem
        while avail:
            bit = avail & -avail
            v = bit.bit_length()-1
            rest = go(v,rem^bit)
            if rest is not None:
                return (v,)+rest
            avail ^= bit
        return None
    t = go(0,(1<<15)-2)
    return (None if t is None else (0,)+t),go.cache_info().currsize

def replay(C,proof):
    # MiniSat is used only for Boolean unit propagation, never search.
    # Retaining deleted clauses is sound for a RUP-only trace.
    added = 0
    with Minisat22(bootstrap_with=C) as check:
        for line in proof:
            if line.startswith('d'):
                continue
            z = list(map(int,line.split()))
            assert z[-1]==0
            cl = z[:-1]
            ok,_ = check.propagate(assumptions=[-x for x in cl])
            assert not ok, ('non-RUP',added,line)
            added += 1
            if not cl:
                return added
            check.add_clause(cl)
    raise AssertionError("no checked empty clause")

def test(shape,seconds):
    C,pool,arc,nlayout,moves = formula(shape)
    stem = ROOT/('-'.join(map(str,shape)))
    cnf = ('p cnf %d %d\n'%(pool.top,len(C)))+''.join(' '.join(map(str,c))+' 0\n' if c else '0\n' for c in C)
    stem.with_suffix('.cnf').write_text(cnf)
    with Glucose4(bootstrap_with=C,with_proof=True) as g:
        timer = Timer(seconds,g.interrupt)
        timer.start()
        try:
            ans = g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is None:
            print(shape,'TIME',nlayout,moves,flush=True)
            return
        if ans:
            model = set(g.get_model())
            out = [sum(1<<j for j in V if i!=j and arc(i,j) in model) for i in V]
            ins = [sum((out[j]>>i)&1 for j in V) for i in V]
            assert all(out[i].bit_count()+ins[i]==12 for i in V)
            m = [min(out[i].bit_count(),ins[i]) for i in V]
            assert m.count(3)==3 and sum(x>=5 for x in m)==12
            cycle,states = hamilton(out)
            print(shape,'SAT outmasks',out,'m',m,'DP',cycle,'states',states,flush=True)
            return
        proof = g.get_proof() or []
    if not proof or proof[-1].strip()!='0':
        proof.append('0')
    raw = ('\n'.join(proof)+'\n').encode()
    stem.with_suffix('.drup').write_bytes(raw)
    n = replay(C,proof)
    stem.with_suffix('.ok').write_text(str(n))
    print(shape,'UNSAT layouts',nlayout,'exchange clauses',moves,'RUP',n,flush=True)

if __name__=='__main__':
    from sys import argv
    budget = float(argv[1]) if len(argv)>1 else 12
    start = monotonic()
    all_shapes = sorted((s for s in shapes(15) if len(s)>1),key=lambda s:(len(s),s))
    print('artifacts',ROOT,'shapes',len(all_shapes),flush=True)
    for s in all_shapes:
        if monotonic()-start>205:
            break
        if not (ROOT/('-'.join(map(str,s))+'.ok')).exists():
            test(s,budget)
'''
script = work/"check.py"
script.write_text(src)
import subprocess, sys
p = subprocess.run([sys.executable,"-u",str(script),"12"],timeout=280)
print("checker exit",p.returncode,"script",script,flush=True)
```
