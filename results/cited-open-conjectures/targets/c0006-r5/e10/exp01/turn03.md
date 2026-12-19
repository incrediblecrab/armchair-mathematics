```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
from base64 import b85encode
from zlib import compress
from pysat.solvers import Solver

# Both surviving four-path profiles contain three disjoint red 7-paths.
# First classify EVERY binary interleaving of two of them, up to renaming.
start = monotonic()
def avoidance(n):
    E = {ij:k for k,ij in enumerate(combinations(range(n),2),1)}
    s = Solver(name="g4")
    add = s.add_clause
    for a,b,c,d,e,f in combinations(range(n),6):
        add([-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[e,f],-E[a,f]])
        add([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]])
    m = len(E)
    for a,b,c in combinations(range(n),3):
        x,y,z = E[a,b],E[b,c],E[a,c]
        add([-x,-y,m+z])
        add([-m-x,-y,2*m+z])
        add([-m-x,-2*m-y,-z])
        add([z,y,3*m+y])
        add([x,z,4*m+z])
        add([-3*m-z,5*m+x])
        add([-4*m-y,6*m+z])
    for z in E.values():
        add([-5*m-z,z,-6*m-z])
    return s,E

def units(chains,E):
    return ([E[i,j] for ch in chains for i,j in zip(ch,ch[1:])] +
            [-E[i,j] for ch in chains for i,j in zip(ch,ch[5:])])

def limited(s,ass,seconds):
    clock = Timer(seconds,s.interrupt)
    clock.daemon = True
    clock.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        clock.cancel()
        clock.join()
        s.clear_interrupt()

n = 14
s,E = avoidance(n)
state = []
words = []
full = (1<<14)-1
for t in combinations(range(1,14),6):
    A = (0,)+t
    mask = sum(1<<i for i in A)
    B = tuple(i for i in range(14) if not (mask>>i)&1)
    words.append((mask,units([A,B],E)))
assert len(words)==comb(14,7)//2
sat_calls = unsat_calls = core_hits = 0
cores = []
for k,(mask,ass) in enumerate(words):
    U = frozenset(ass)
    if any(c <= U for c in cores):
        state.append(0)
        core_hits += 1
        continue
    if monotonic()-start > 188:
        state.extend([2]*(len(words)-k))
        break
    ans = limited(s,ass,5)
    if ans is True:
        state.append(1)
        sat_calls += 1
    elif ans is False:
        state.append(0)
        unsat_calls += 1
        cores.append(frozenset(s.get_core()))
    else:
        state.append(2)
s.delete()
print("pair words: SAT, UNSAT, unknown:", *(state.count(i) for i in (1,0,2)),
      "solver calls SAT/UNSAT, core skips:",sat_calls,unsat_calls,core_hits,flush=True)
print("pair states in combinations(range(1,14),6) order, zlib/base85:",
      b85encode(compress(bytes(state),9)).decode(),flush=True)

# Trie pruning retains unknown words, so excluded triple interleavings
# are rigorously impossible even if some pair tests timed out.
allow = {0}
for (mask,_),st in zip(words,state):
    if st!=0:
        for w in (mask,full^mask):
            code=0
            for i in range(14):
                code=2*code+1+((w>>i)&1)
                allow.add(code)

pairs=((0,1),(0,2),(1,2))
group=[]
num=[0,0,0]
def triples(codes):
    if len(group)==21:
        yield tuple(group)
        return
    for j in range(3):
        if num[j]==7 or (j and not num[j-1]):
            continue
        new=tuple(2*v+1+(j==a) if j==a or j==b else v
                  for v,(a,b) in zip(codes,pairs))
        if not all(v in allow for v in new):
            continue
        num[j]+=1
        group.append(j)
        yield from triples(new)
        group.pop()
        num[j]-=1

# Test actual triple colourability, not just pairwise compatibility.
s,E = avoidance(21)
good = bad = unknown = 0
all_done = False
it = triples((0,0,0))
for w in it:
    if monotonic()-start > 265:
        break
    chains=[[i for i,j in enumerate(w) if j==a] for a in range(3)]
    ans=limited(s,units(chains,E),min(4,max(.1,266+start-monotonic())))
    if ans is None:
        unknown+=1
    elif not ans:
        bad+=1
    else:
        good+=1
        model=set(s.get_model())
        red={ij for ij,v in E.items() if v in model}
        nr=nb=0
        for a,b,c,d,e,f in combinations(range(21),6):
            nr+=all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
            nb+=all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
        assert nr==nb==0
        print("verified triple projection:",''.join(map(str,w)),nr,nb,
              [format(sum(1<<(j-i-1) for j in range(i+1,21) if (i,j) in red),'x')
               for i in range(20)],flush=True)
        break
else:
    all_done=True
s.delete()
print("triple projections tested: SAT/UNSAT/unknown",good,bad,unknown,
      "exhausted compatible words:",all_done,flush=True)
```
