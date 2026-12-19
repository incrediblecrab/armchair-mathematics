```python
from itertools import combinations_with_replacement, product
from collections import Counter
import networkx as nx
import time, signal

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

rim = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
def add(G,t):
    return tuple(a | (((t>>i)&1)<<len(G)) for i,a in enumerate(G))+(t,)

def paths(G):
    count = [0]*6
    def step(v,avail,k):
        count[k-1] += 1
        if k<6:
            for w in bits(avail&G[v]):
                step(w,avail&~G[v],k+1)
    for v in range(len(G)):
        step(v,((1<<len(G))-1)^(1<<v),1)
    return count

def templates(G,ext):
    pos = [p for p in range(6) if p not in ext]
    ans = set()
    def rec(j,vs,used,allowed):
        if j==len(pos):
            tr = [sum(1<<v for p,v in zip(pos,vs) if abs(p-q)==1) for q in ext]
            ans.add((used,*sorted(tr)))
            return
        prev = G[vs[-1]] if vs else 0
        cand = allowed
        if j:
            cand &= prev if pos[j]==pos[j-1]+1 else ~prev
        for v in bits(cand):
            b = 1<<v
            rec(j+1,vs+(v,),used|b,allowed&~b&~prev)
    rec(0,(),0,(1<<len(G))-1)
    return ans

class Arena:
    def __init__(self,G,candidates):
        self.G = G
        n = self.n = len(G)
        self.seed = (1<<n)-1
        forbidden = {}
        for i in range(3):
            for m,x in templates(G,(i,)):
                forbidden.setdefault(m,set()).add(x)
        T = self.T = sorted(t for t in candidates if t&63 and
                            all((m&t) not in xs for m,xs in forbidden.items()))
        h = len(T)
        tail = (1<<h)-1
        hit = [sum(1<<j for j,t in enumerate(T) if t&(1<<i)) for i in range(n)]
        B = {}
        def bucket(m,x):
            if (m,x) not in B:
                s = tail
                for i in bits(m):
                    s &= hit[i] if x&(1<<i) else ~hit[i]
                B[m,x] = s
            return B[m,x]
        pairs = set()
        for i in range(3):
            pairs.update(templates(G,(i,i+1)))
        outside = [tail]*h
        for m,x,y in pairs:
            a,b = bucket(m,x),bucket(m,y)
            if a and b:
                for j in bits(a):
                    outside[j] &= ~b
                if x!=y:
                    for j in bits(b):
                        outside[j] &= ~a
        self.N = [g | (1<<i) | (hit[i]<<n) for i,g in enumerate(G)]
        self.N += [t | ((outside[j] | (1<<j))<<n) for j,t in enumerate(T)]
        self.all = (1<<(n+h))-1
        C = list(combinations_with_replacement(range(n),3))
        ix = {c:j for j,c in enumerate(C)}
        adj = [tuple(bits(g | (1<<i))) for i,g in enumerate(G)]
        self.moves = [tuple(sorted({ix[tuple(sorted(d))]
                         for d in product(*(adj[v] for v in c))})) for c in C]
        self.safe = [self.all & ~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in C]

    def solve(self,allow,history=False):
        S = [s&allow for s in self.safe]
        hist = []
        while True:
            if history:
                hist.append((sum(x.bit_count() for x in S),sum(map(bool,S))))
            elif 0 in S:
                return True
            pred = {}
            for x in set(S):
                u = 0
                for j in bits(x):
                    u |= self.N[j]
                    if u==self.all:
                        break
                pred[x] = u
            p = [pred[x] for x in S]
            D = []
            for x,opts in zip(S,self.moves):
                for i in opts:
                    x &= p[i]
                    if not x:
                        break
                D.append(x)
            if D==S:
                return (0 in S,hist) if history else (0 in S)
            S = D

    def split(self):
        if self.solve(self.all):
            return []
        if not self.solve(self.seed):
            return None
        safe = min(self.safe,key=lambda q:((q&self.seed).bit_count(),q.bit_count(),q))
        kept = self.seed
        omitted = []
        def restore(js):
            nonlocal kept
            if not js:
                return
            m = sum(1<<j for j in js)
            if self.solve(kept|m):
                kept |= m
            elif len(js)==1:
                omitted.append(self.T[js[0]-self.n])
            else:
                k = len(js)//2
                restore(js[:k])
                restore(js[k:])
        ext = self.all^self.seed
        restore(list(bits(ext&~safe)))
        restore(list(bits(ext&safe)))
        return omitted

def image(t,p):
    return sum(1<<p[i] for i in bits(t))

def child_orbits(A,omitted):
    G = A.G
    H = nx.Graph()
    for i,a in enumerate(G):
        H.add_node(i,rim=(i<6))
        H.add_edges_from((i,j) for j in bits(a) if j<i)
    GM = nx.algorithms.isomorphism.GraphMatcher
    T = set(A.T)
    autos = [p for p in GM(H,H,node_match=lambda a,b:a==b).isomorphisms_iter()
             if all(image(t,p) in T for t in T)]
    todo = set(omitted)
    while todo:
        t = min(todo)
        orbit = {image(t,p) for p in autos}
        # Relabel a completion containing any member of this orbit to contain t.
        # Later siblings need only cover completions missing the whole orbit.
        yield t,tuple(sorted(T))
        todo -= orbit
        T -= orbit

class Budget(Exception):
    pass
def stop(*args):
    raise Budget
signal.signal(signal.SIGALRM,stop)
signal.alarm(250)
start = time.monotonic()
front = [((),rim,tuple(range(1,64)))]
for depth in range(9):
    nxt,closed,splits,sizes,examples = [],0,Counter(),[],[]
    try:
        for i,(seq,G,cand) in enumerate(front):
            A = Arena(G,cand)
            o = A.split()
            if o is None:
                print("CANDIDATE sequence, adjacency masks, oriented paths, unrestricted fixed point:",
                      seq,G,paths(G),A.solve(A.seed,True),flush=True)
                raise SystemExit
            if not o:
                closed += 1
            else:
                children = list(child_orbits(A,o))
                splits[len(children)] += 1
                if len(examples)<8:
                    examples.append((seq,o,[t for t,_ in children]))
                b = 1<<len(G)
                for t,T in children:
                    nxt.append((seq+(t,),add(G,t),T+tuple(x|b for x in T)))
            sizes.append(len(A.T))
    except Budget:
        print("CUTOFF depth",depth,"finished",len(sizes),"of",len(front),
              "closed",closed,"splits",dict(splits),"generated children",len(nxt),
              "first untouched",front[len(sizes)][0],"examples",examples,flush=True)
        break
    print("depth",depth,"tested",len(sizes),"closed",closed,"split histogram",dict(splits),
          "next",len(nxt),"type range", (min(sizes),max(sizes)),
          "seconds",round(time.monotonic()-start,2),"examples",examples,flush=True)
    if not nxt:
        print("ALL BRANCHES CLOSED",flush=True)
        break
    front = nxt
signal.alarm(0)
```
