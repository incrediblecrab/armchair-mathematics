```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def paths6(A,limit=96):
    out = []
    def walk(p,avail):
        x = p[-1]
        for j in bits(A[x]&avail):
            if len(p)==5:
                if p[0]<j:
                    out.append(p+(j,))
            else:
                walk(p+(j,),avail & ~A[x])
            if len(out)>=limit:
                break
    for i in range(len(A)):
        walk((i,),((1<<len(A))-1)^(1<<i))
        if len(out)>=limit:
            break
    return out

def parts(A,m):
    while m:
        c = f = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&m&~c
            c |= f
        yield c
        m ^= c

def game(A,H,k):
    B = [a|1<<i for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(len(A)),k))
    ix = {c:i for i,c in enumerate(C)}
    S,moves = [],[]
    for c in C:
        m = H
        for i in c:
            m &= ~B[i]
        S.append(m)
        moves.append({ix[tuple(sorted(d))] for d in product(*(bits(B[i]) for i in c))})
    while True:
        reach = []
        for m in S:
            u = 0
            for i in bits(m):
                u |= B[i]
            reach.append(u)
        T = []
        for m,ds in zip(S,moves):
            for d in ds:
                m &= reach[d]
                if not m:
                    break
            T.append(m)
        if T==S:
            return S
        S=T

C = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
D6 = [[sum(1<<((a+s*i)%6) for i in bits(m)) for m in range(64)]
      for s in (-1,1) for a in range(6)]
@lru_cache(None)
def endpoint(A,m):
    B = ext(A,m)
    def walk(i,av):
        return 1+max((walk(j,av&~B[i]) for j in bits(B[i]&av)),default=0)
    return walk(len(A),(1<<len(A))-1)

cycle = [m for m in range(1,63) if m.bit_count()<=5 and not paths6(ext(C,m),1)]
todo = [(5,(1,2,2,2,2)), (6,(1,1,1,1,1,3)), (6,(2,2,2,2)),
        (6,(1,1,2,2,2)), (6,(1,1,1,1,2,2)), (6,(1,1,1,1,1,1,2)),
        (6,(1,)*8), (7,(1,)*7), (8,(1,)*6)]
# Here each component in the nine outstanding shapes is a clique.
def run(q,shape,deadline):
    K = list(C)
    groups = []
    for k in shape:
        v = tuple(range(len(K),len(K)+k))
        groups.append(v)
        m = sum(1<<j for j in v)
        K.extend(m^(1<<j) for j in v)
    h = len(K)
    n = h+q
    assert n==20
    X = tuple(range(h,n))
    opts = []
    for m in cycle:
        for t in range(6-m.bit_count()):
            for ss in combinations(range(6,h),t):
                s = set(ss)
                orders = [endpoint(C,m)]
                for v in groups:
                    k = len(s.intersection(v))
                    if k:
                        orders.append(2 if k==len(v) else 3)
                orders.sort(reverse=True)
                if len(orders)==1 or orders[0]+orders[1]<=6:
                    opts.append(m|sum(1<<i for i in ss))
    pool = IDPool()
    tr = pool.id()
    stats = Counter()
    with Solver(name="g4",bootstrap_with=[[tr]]) as sol:
        def add(*ls):
            if tr not in ls:
                sol.add_clause([l for l in ls if l!=-tr])
        def both(a,b):
            if -tr in (a,b) or a==-b:
                return -tr
            if a==tr or a==b:
                return b
            if b==tr:
                return a
            v=pool.id()
            add(-v,a)
            add(-v,b)
            return v
        def lex(a,b):
            p=tr
            for x,y in zip(a,b):
                add(-p,-x,y)
                t=pool.id()
                add(-p,-x,-y,t)
                add(-p,x,y,t)
                p=t
        E=[[-tr]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            a=(tr if K[i]>>j&1 else -tr) if j<h else pool.id()
            E[i][j]=E[j][i]=a
        for row in E:
            ls=[l for l in row if abs(l)!=tr]
            k=row.count(tr)
            if k+len(ls)>5:
                sol.append_formula(CardEnc.atmost(ls,5-k,vpool=pool,encoding=EncType.seqcounter).clauses)
            if k<2:
                sol.append_formula(CardEnc.atleast(ls,2-k,vpool=pool,encoding=EncType.seqcounter).clauses)
        cols=list(range(5,-1,-1))+list(range(h-1,5,-1))
        for x in X:
            valid=(opts if x!=X[0] else [m for m in opts if (m&63)==min(p[m&63] for p in D6)])
            vals={sum(((m>>i)&1)<<j for j,i in enumerate(cols)) for m in valid}
            def trie(j,vs,block):
                if not vs:
                    add(*block)
                elif j<len(cols) and len(vs)!=1<<(len(cols)-j):
                    l=E[x][cols[j]]
                    trie(j+1,{a>>1 for a in vs if not a&1},block+[l])
                    trie(j+1,{a>>1 for a in vs if a&1},block+[-l])
            trie(0,vals,[])
        for x,y in zip(X,X[1:]):
            lex([E[x][i] for i in cols],[E[y][i] for i in cols])

        # Simultaneous row and column lex leaders: a row-major minimum
        # satisfies both. Column blocks follow the actual order in cols.
        for v in groups:
            vv=list(reversed(v))
            for i,j in zip(vv,vv[1:]):
                lex([E[x][i] for x in X],[E[x][j] for x in X])
        for k in set(shape):
            blocks=[v[::-1] for v in groups[::-1] if len(v)==k]
            for a,b in zip(blocks,blocks[1:]):
                lex([E[x][i] for x in X for i in a],[E[x][i] for x in X for i in b])
        for v in groups:
            add(*(E[x][i] for x in X for i in v))
        for i in range(n):
            for j in range(n):
                if i!=j:
                    add(*(both(E[i][r],-E[j][r]) for r in range(n) if r not in (i,j)))
        for c in combinations(range(n),3):
            al=[]
            for r in range(n):
                if r in c:
                    continue
                t=tr
                for i in c:
                    t=both(t,-E[i][r])
                if t==tr:
                    al=[tr]
                    break
                if t!=-tr:
                    al.append(t)
            add(*al)

        pairs = tuple(combinations(range(6),2))
        cuts=set()
        templates=set()
        def cut(p):
            clause=tuple(sorted({l for i,j in pairs if abs(l:=E[p[i]][p[j]]*(-1 if j==i+1 else 1))!=tr}))
            if clause not in cuts:
                cuts.add(clause)
                add(*clause)
        while monotonic()<deadline:
            sol.conf_budget(600)
            ans=sol.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "UNSAT",dict(stats),len(cuts)
            model=set(sol.get_model())
            A=tuple(sum(1<<j for j,l in enumerate(row) if l in model) for row in E)
            pp=paths6(A)
            if pp:
                stats["path models"]+=1
                for p in pp:
                    xx=[i for i in p if i>=h]
                    if len(xx)<=3:
                        template=tuple(i if i<h else -1-xx.index(i) for i in p)
                        if template in templates:
                            continue
                        templates.add(template)
                        for zz in permutations(X,len(xx)):
                            cut(tuple(i if i>=0 else zz[-i-1] for i in template))
                    else:
                        cut(p)
                continue
            stats["P6-free models"]+=1
            F=(1<<n)-1
            for v in sorted(range(n),key=lambda i:-A[i].bit_count()):
                if not any(all(game(A,H,2)) for H in parts(A,F&~(A[v]|1<<v)) if H.bit_count()>=10):
                    stats["failed guarded component"]+=1
                    break
            else:
                print("ALL-ROOT SURVIVOR; adjacency bitmasks:",A,flush=True)
                S=game(A,F,3)
                print("Full fixed point states/openings/total/min:",sum(m.bit_count() for m in S),
                      sum(map(bool,S)),len(S),min(map(int.bit_count,S)),flush=True)
                if all(S):
                    return "COUNTEREXAMPLE",dict(stats),len(cuts)
            add(*(-l if l in model else l for i,j in combinations(range(n),2) if abs(l:=E[i][j])!=tr))
        return "budget",dict(stats),len(cuts)

start=monotonic()
pending=[]
for i,(q,shape) in enumerate(todo):
    now=monotonic()
    stop=now+max(0,(start+267-now)/(len(todo)-i))
    result=run(q,shape,stop)
    print("q, clique sizes:",q,shape,"status, model counts, distinct P6 cuts:",result,flush=True)
    if result[0]=="budget":
        pending.append((q,shape))
    if result[0]=="COUNTEREXAMPLE":
        break
print("Outstanding shapes:",pending)
```
