```python
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver

LF = [tuple(map(int,s)) for s in "019 089 126 167 179 236 345 356 789".split()]
LM = [f for f in LF if f not in [(0,8,9),(7,8,9)]]
def edges(F):
    return {tuple(sorted(e)) for f in F for e in combinations(f,2)}
def neighborhoods(n,F):
    ns=[set() for _ in range(n)]
    for a,b in edges(F): ns[a].add(b); ns[b].add(a)
    return ns
ns=neighborhoods(10,LF)
touched=set().union(*map(set,LM))
assert set(range(8))<=touched
def canonical(x):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in x)
W=sorted({x[:8] for y in product(range(4),repeat=8) for x in [(0,1)+y]
          if canonical(x[:8])==x[:8] and all(len({x[v] for v in f})==3 for f in LM)
          and all(len({x[u] for u in ns[v]})>=min(3,len(ns[v]))
                  for v in range(10) if v not in touched)})
assert len(W)==32
bad={e for e in edges(LF) if e[0]+1<e[1]<8}
tag=(1,2,3,4,5,6,7,None,0)
def permitted(i,j):
    a,b=tag[i],tag[j]
    return a is None or b is None or tuple(sorted((a,b))) not in bad

# Encode a downward-closed relation on 2 or 3 exposed masks.
L=tuple(sorted([x for x in range(1,16) if x.bit_count()<3]+[15],
               key=lambda x:(x.bit_count(),x)))
def cap(x): return 15 if x.bit_count()>=3 else x
@lru_cache(None)
def down(t):
    bits=0
    for p in product(*[[i for i,x in enumerate(L) if x&m==x] for m in t]):
        k=0
        for i in p: k=11*k+i
        bits|=1<<k
    return bits
@lru_cache(None)
def maximal(q,k):
    result=[]
    while q:
        j=q.bit_length()-1; t=[]
        for _ in range(k):
            j,r=divmod(j,11); t.append(L[r])
        t=tuple(reversed(t)); result.append(t); q &= ~down(t)
    return result

mat=[]; ids={}
def inter(t):
    t=tuple(t)
    if t not in ids: ids[t]=len(mat); mat.append(t)
    return ids[t]
Z=inter([0]*16)
@lru_cache(None)
def entries(a):
    return [(i//4,i%4,q) for i,q in enumerate(mat[a]) if q]
@lru_cache(None)
def contained(a,b):
    return a==b or a==Z or (b!=Z and all(x&y==x for x,y in zip(mat[a],mat[b])))
def le(A,B):
    return all(contained(a,b) for a,b in zip(A,B))
@lru_cache(None)
def local(op,A,B):
    T=[0]*16
    for a,c,p in entries(A):
        for d,b,q in entries(B):
            if c!=d: continue
            i=4*a+b
            if op=="m":
                if len({a,b,c})==3: T[i]=down((15,15))
            elif op=="c":
                for u,v,h in maximal(p,3):
                    for w,z,g in maximal(q,3):
                        if (v|w).bit_count()>=3: T[i]|=down((u,z,cap(h|g)))
            else:
                for u,v in maximal(p,2):
                    for w,z in maximal(q,2):
                        if (v|w).bit_count()>=int(op):
                            T[i]|=down((cap(u|(1<<b)),cap(z|(1<<a))))
    return inter(T)
@lru_cache(None)
def unary(op,A,h):
    T=[0]*16
    for a,b,p in entries(A):
        i=4*a+b
        if op in ("s1","h1"):
            if len({a,b,h})==3: T[i]=down((15,)*(3 if op=="s1" else 2))
        elif op=="s0":
            for u,v in maximal(p,2):
                T[i]|=down((cap(u|(1<<h)),cap(v|(1<<h)),(1<<a)|(1<<b)))
        else:
            for u,v,g in maximal(p,3):
                if g==15: T[i]|=down((cap(u|(1<<b)),cap(v|(1<<a))))
    return inter(T)
@lru_cache(None)
def combine(t):
    r=[0]*16
    for a in t:
        for i,q in enumerate(mat[a]): r[i]|=q
    return inter(r)
@lru_cache(None)
def edge(i,j):
    def one(w):
        T=[0]*16
        for a,b in product(range(4),repeat=2):
            if i!=7 and w[tag[i]]!=a or j!=7 and w[tag[j]]!=b: continue
            T[4*a+b]=down((1<<b if i==7 else 15,1<<a if j==7 else 15))
        return inter(T)
    return tuple(map(one,W))
def image(op,AB):
    if op[0]=="s": return tuple(unary(op,a,h) for a in AB[0] for h in range(4))
    if op[0]=="h":
        A=AB[0]
        return tuple(combine(tuple(unary(op,A[i+h],h) for h in range(4)))
                     for i in range(0,len(A),4))
    return tuple(local(op,a,b) for a,b in zip(*AB))

intervals=[(i,i+d) for d in range(9) for i in range(9-d) if d or i==7]
K=[(k,i,j) for i,j in intervals for k in "EPSCD"]
front={v:{} for v in K}
def rules(k,i,j):
    ok=permitted(i,j)
    if k=="E":
        if ok and (j==i+1 or (i,j) in ((7,7),(6,8))): yield "e",()
    if k=="S":
        for f,m in product("EP","01"): yield "s"+m,((f,i,j),)
    if k=="D" and ok:
        for m in "01": yield "h"+m,(("C",i,j),)
    for t in range(i,j+1):
        if not (i<t<j or t==7): continue
        if k=="C":
            for a in "SC": yield "c",((a,i,t),("S",t,j))
        if k=="P" and ok:
            for a,b in product("EP",repeat=2):
                for op in ("2" if a==b=="E" else "3","m"):
                    yield op,((a,i,t),(b,t,j))
        if k=="D" and ok:
            for a,b in ["DE","DP","ED","PD"]:
                for op in ("3","m"): yield op,((a,i,t),(b,t,j))

def images(key):
    k,i,j=key
    for op,children in rules(*key):
        if op=="e":
            yield (op,),edge(i,j),("e",i,j)
        else:
            for p in product(*[list(front[ch].items()) for ch in children]):
                A,w=zip(*p)
                yield (op,)+A,None,(op,)+w

for key in K:
    F=front[key]; seen=set()
    while True:
        changed=False
        for spec,T,w in images(key):
            if spec in seen: continue
            seen.add(spec)
            if T is None: T=image(spec[0],spec[1:])
            if any(le(U,T) for U in F): continue
            for U in list(F):
                if le(T,U): del F[U]
            F[T]=w; changed=True
        if not changed: break

# Check the finished antichains as an inductive invariant, without relying
# on insertion order, the worklist seen sets, or any intermediate frontier.
checked=Counter()
for key in K:
    for spec,T,_ in images(key):
        if T is None: T=image(spec[0],spec[1:])
        assert any(le(U,T) for U in front[key])
        checked[key[0]]+=1
print("closed rule instances E P S C D",*[checked[k] for k in "EPSCD"],flush=True)
print("sum of final frontier sizes E P S C D",
      *[sum(len(front[k,i,j]) for i,j in intervals) for k in "EPSCD"],flush=True)

# Decode every extremal root tree, and independently solve the unrestricted
# coloring problem on its actual glued, guarded graph, for all 32 words.
def rebuild(tree):
    def leaves(t):
        if t[0]=="e": return [t[1],t[2]]
        if len(t)==2: return leaves(t[1])
        a,b=leaves(t[1]),leaves(t[2])
        assert a[-1]==b[0]
        return a+b[1:]
    labels=leaves(tree)
    new=10; path=[]
    for i in labels:
        if i==7: path.append(new); new+=1
        else: path.append(tag[i])
    assert len(set(path))==len(path)
    h=new
    faces=[]; marks=[]
    def add(f,m):
        faces.append(f)
        if m: marks.append(f)
    def visit(t,k):
        op=t[0]
        if op=="e": return k+1
        if len(t)==2:
            j=visit(t[1],k); add((h,path[k],path[j]),op[1]=="1")
        else:
            l=visit(t[1],k); j=visit(t[2],l)
            if op!="c": add((path[k],path[l],path[j]),op=="m")
        return j
    assert visit(tree,0)==len(path)-1 and len(faces)==len(path)
    assert edges(faces)&edges(LF)=={(i,i+1) for i in range(7)}
    core=LF+faces; G=[*core]; v=h+1
    for a,b,c in LM+marks:
        G.extend([(v,a,b),(v,b,c),(v,c,a)]); v+=1
    return neighborhoods(v,G),faces,marks,len(path)+1

def certify(ns,T):
    def lit(v,c): return 4*v+c+1
    cnf=[]
    for v,N in enumerate(ns):
        cnf.append([lit(v,c) for c in range(4)])
        cnf += [[-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2)]
        for s in combinations(range(4),min(3,len(N))-1):
            cnf.append([lit(u,c) for u in N for c in range(4) if c not in s])
    with Solver(name="g3",bootstrap_with=cnf) as solver:
        for i,w in enumerate(W):
            ok=solver.solve(assumptions=[lit(v,c) for v,c in enumerate(w)])
            assert ok==(T[i]!=Z)
            if ok:
                pos=set(solver.get_model())
                x=[next(c for c in range(4) if lit(v,c) in pos) for v in range(len(ns))]
                assert all(len({x[u] for u in N})>=min(3,len(N)) for N in ns)
    return len(cnf)

root=front["D",0,8]
counts=Counter(); words=set(); examples=[]
for T,t in root.items():
    ext=[w for w,a in zip(W,T) if a!=Z]
    assert len(ext)==1
    words.add(ext[0])
    N,F,M,n=rebuild(t)
    clauses=certify(N,T)
    counts[n]+=1
    examples.append((n,len(M),''.join(map(str,ext[0])),F,M,len(N),clauses))
assert len(root)==len(words)==32
print("full-graph SAT audit: 32 SAT, 992 UNSAT under specified seam words")
print("orders of decoded one-hub root representatives",sorted(counts.items()))
print("small sharp example (core order, right marks, word, right faces, marked faces, guarded order, clauses):",
      min(examples))
```
