```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
C = combinations
A, B = tuple(range(12)), tuple(range(12,19))
corepairs = list(C(A,2))
cv = {e:i+1 for i,e in enumerate(corepairs)}
steps = ((0,5),(1,5),(1,4),(2,4),(2,3))
small = [[-cv[e] for e in C(q,2)] for q in C(A,3)]
small += [[cv[q[i],q[j]] for i,j in steps] for q in C(A,6)]
catalog = []
with Solver(name='g4', bootstrap_with=small) as s:
    while s.solve():
        pos=set(s.get_model())
        m=sum(1<<i for i in range(66) if i+1 in pos)
        catalog.append(m)
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(66)])
catalog.sort()
assert sha256(b''.join(m.to_bytes(9,'little') for m in catalog)).hexdigest() == 'be60421eec8f150935468ab35028216937105a3d56a97c9d44ffae62aa989c06'

ep=list(C(range(19),2))
E={e:i+1 for i,e in enumerate(ep)}
top=len(E)
def fresh():
    global top
    top+=1
    return top
def edge(i,j):
    return E[min(i,j),max(i,j)]
# Each order comparison X[a,b] means a precedes b in the merged order.
X={(a,b):fresh() for a in A for b in B}
F=[]
for a in A[:-1]:
    for b in B:
        F.append([-X[a+1,b],X[a,b]])
for a in A:
    for b in B[:-1]:
        F.append([-X[a,b],X[a,b+1]])
ones={edge(*e) for i,e in enumerate(corepairs) if all(m>>i&1 for m in catalog)}
zeros={edge(*e) for i,e in enumerate(corepairs) if not any(m>>i&1 for m in catalog)}
print("core fixed red, fixed blue, varying:",len(ones),len(zeros),66-len(ones)-len(zeros),flush=True)
F += [[i] for i in ones] + [[-i] for i in zeros]
vary=[(i,edge(*e)) for i,e in enumerate(corepairs) if edge(*e) not in ones|zeros]
# A trie of the projections forbids precisely missing children.
vary.sort(key=lambda p:abs(len(catalog)-2*sum(m>>p[0]&1 for m in catalog)))
def trie(ms,d,prefix):
    if d==len(vary):
        return
    i,x=vary[d]
    for b in (0,1):
        block=[m for m in ms if (m>>i)&1==b]
        neg=x if b==0 else -x
        if block:
            trie(block,d+1,prefix+[neg])
        else:
            F.append(prefix+[neg])
trie(catalog,0,[])

sel=[fresh() for b in B]
F.append(sel)
for b,p in zip(B,sel):
    F.extend([[-p,edge(a,b)] for a in A])
    F.extend([[-p,-edge(b,c)] for c in B if c!=b])
def append_reduced(cl):
    if any(v in ones or -v in zeros for v in cl):
        return
    F.append([v for v in cl if v not in zeros and -v not in ones])
for q in C(range(19),4):
    append_reduced([-edge(*e) for e in C(q,2)])
# Existence of a blue path is tested in every shuffle of each six-set.
# Only adjacent comparisons in the sorted six-tuple are necessary.
numorders=Counter()
patterns={}
for t in range(7):
    patterns[t]=[]
    for inds in C(range(6),t):
        a=b=0
        pat=[]
        for i in range(6):
            if i in inds:
                pat.append(a); a+=1
            else:
                pat.append(t+b); b+=1
        patterns[t].append(pat)
for t in range(7):
    for aa in C(A,t):
        for bb in C(B,6-t):
            vertices=aa+bb
            for pat in patterns[t]:
                q=tuple(vertices[j] for j in pat)
                path=[edge(q[i],q[j]) for i,j in steps]
                if any(v in ones for v in path):
                    continue
                path=[v for v in path if v not in zeros]
                for i,j in zip(q,q[1:]):
                    if i<12<=j:
                        path.append(-X[i,j])
                    elif j<12<=i:
                        path.append(X[j,i])
                F.append(path)
                numorders[t]+=1
def atmost(lits,k,guard=None):
    global top
    if len(lits)<=k:
        return
    enc=CardEnc.atmost(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    top=enc.nv
    F.extend(enc.clauses if guard is None else [[-guard]+cl for cl in enc.clauses])
for i in range(19):
    lits=[edge(i,j) for j in range(19) if j!=i]
    atmost([x for x in lits if x not in ones|zeros],12-sum(x in ones for x in lits))
# A red pair has a blue clique as its common red neighbourhood, of size <=5.
# In particular, if b,c outside the core are red-adjacent, their common
# red neighbours in the core must contain no core red edge and have size <=5.
for b,c in C(B,2):
    common=[]
    for a in A:
        z=fresh()
        F.append([-edge(a,b),-edge(a,c),z])
        common.append(z)
    atmost(common,5,edge(b,c))
print("N19 joint instance:",top,"vars",len(F),"clauses; path clauses by #core",dict(sorted(numorders.items())),flush=True)

# Try a joint refutation first, then individual pivot ranks if unresolved.
# Each individual proof is generated with a literal *clause*, not an assumption.
def run(units,budget,tag):
    G=F+[[u] for u in units]
    with Solver(name='g4',bootstrap_with=G,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        print(tag,ans,s.accum_stats(),"elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos=set(s.get_model())
            order=sorted(range(19),key=lambda u:
                (u+sum(X[u,b] not in pos for b in B)) if u<12 else
                (u-12+sum(X[a,u] in pos for a in A)))
            red={q for q in C(range(19),2) if edge(order[q[0]],order[q[1]]) in pos}
            K=sum(all(e in red for e in C(q,2)) for q in C(range(19),4))
            H=sum(all(tuple(sorted((q[i],q[j]))) not in red for i,j in steps)
                  for q in C(range(19),6))
            assert K==H==0
            print("19 CERT",hex(sum(1<<i for i,e in enumerate(ep) if e in red)),
                  len(red),K,H,"order",order,flush=True)
            return True
        if ans is None:
            return None
        proof=s.get_proof()
    added=0
    with Solver(name='m22',bootstrap_with=G) as ch:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':
                continue
            assert w[-1]=='0'
            cl=list(map(int,w[:-1]))
            assert not ch.propagate(assumptions=[-x for x in cl])[0],(tag,added,cl)
            ch.add_clause(cl)
            added+=1
        assert not ch.propagate()[0]
    print(tag,"RUP checked",added,flush=True)
    return False
ans=run([],14000,"joint")
if ans is None:
    status={}
    for r in (0,6,3,1,5,2,4):
        if monotonic()-start>210:
            break
        status[r]=run([sel[r]],6500,"pivot rank "+str(r))
        if status[r] is True:
            break
    print("individual pivot ranks (zero-based among the seven outsiders)",status,flush=True)
```
