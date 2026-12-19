```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json, shutil, tempfile
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="splitroot-"))
print("work", str(work), "C++", shutil.which("g++"), flush=True)

# A=0..4 (outdegree 3), B=5..9 (indegree 3).
# In a passing four-copy graph, each private heavy component is a tree
# with exactly one heavy terminal contact. Two contacts in a component
# give a cycle using two identical copies (or a cycle in one copy).
# There are 10 private heavy vertices and 10 heavy edges per copy
# counting contacts, so no component can be contact-free.
def code(g, v, p):
    return "(" + "".join(sorted(code(g,w,v) for w in g[v] if w != p)) + ")"

trees = []
for n in range(1,11):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    seen = set()
    for g in gs:
        for r in g:
            c = code(g,r,-1)
            if c in seen:
                continue
            seen.add(c)
            if any(g.degree(v) + (v==r) > 4 for v in g):
                continue
            dist = nx.single_source_shortest_path_length(g,r)
            for rootB in (0,1):
                bs = sum((d%2)^rootB for d in dist.values())
                if max(bs,n-bs) <= 5:
                    trees.append((rootB,c,n-bs,bs))
trees.sort()
cases = []
raw = Counter()
bounded = Counter()
def emit(parts,ra,rb):
    # Reversal exchanges the two colors, so keep rb>=ra.
    if rb < ra or not (ra+rb):
        return
    raw[ra,rb] += 1
    # For a root with child shores F_i, all F_i are private, disjoint,
    # avoid the root, and contain no other private heavy/light neighbor
    # of the root. The root has three private neighbors in its high
    # direction. Thus sum_i(|F_i|-1)<=10-1-3=6. A child subtree of
    # order s needs |F_i|>=s+1 (the degree-excess branch bound).
    if any(t[2]+t[3] > 7 for t in parts):
        return
    bounded[ra,rb] += 1
    counts=[0,5]
    parent=[None]*10
    for rb0,c,_,_ in parts:
        stack=[]
        for ch in c:
            if ch==')':
                stack.pop()
            else:
                col=rb0 ^ (len(stack)%2)
                v=counts[col]; counts[col]+=1
                parent[v]=stack[-1] if stack else -1
                stack.append(v)
    assert counts==[5,10]
    cases.append(parent)

def build(i,a,b,ra,rb,parts):
    if (a,b)==(5,5):
        emit(parts,ra,rb)
        return
    for j in range(i,len(trees)):
        r,c,da,db=trees[j]
        if a+da>5 or b+db>5 or ra+(1-r)>2 or rb+r>2:
            continue
        build(j,a+da,b+db,ra+(1-r),rb+r,parts+[trees[j]])
# At least one A->root and root->B are needed: delete the two
# A matching tails, or the two B matching heads, respectively.
build(0,0,0,0,0,[])
(work/"cases.json").write_text(json.dumps(cases))
print("root-count (T->A,B->T): all forest shapes; then largest tree <=7")
print(sorted(raw.items()),sum(raw.values()))
print(sorted(bounded.items()),len(cases))

# Independently enumerate local strong-connectivity deletion sets.
for n in (11,13,43):
    print("order",n,"deletions",sum(1 for k in range(3) for _ in combinations(range(n),k)))
print("sample parent vectors",cases[:3])
```
