```python
from pathlib import Path
import tempfile, subprocess, sys, time

work = Path(tempfile.mkdtemp(prefix="p8c4_midpoint_", dir=".")).resolve()
print("Artifact directory:", work, flush=True)
src = r'''
from itertools import combinations
from pathlib import Path
import gzip, hashlib, json, sys, time
from pysat.solvers import Solver, Minisat22

root = Path(__file__).resolve().parent
V = range(24)
pairs = list(combinations(V,2))

def build():
    B = {e:i+1 for i,e in enumerate(pairs)}
    nv = len(B)
    C = []
    def new():
        nonlocal nv
        nv += 1
        return nv
    def edge(i,j):
        return B[min(i,j),max(i,j)]

    # T[i,k] means rank(i)>k, k=1,2,3. No contiguity assumption.
    T = { (i,k):new() for i in V for k in (1,2,3) }
    for i in V:
        C.extend([[-T[i,2],T[i,1]],[-T[i,3],T[i,2]]])
    for (i,j),b in B.items():
        C.extend([[-b,T[j,1]],[-b,-T[i,1],T[j,2]],
                  [-b,-T[i,2],T[j,3]],[-b,-T[i,3]]])
        # Saturate the two rank jumps of size two.
        C.extend([[T[i,1],-T[j,2],T[j,3],b],
                  [-T[i,1],T[i,2],-T[j,3],b]])
    for a,b,c,d in combinations(V,4):
        C.append([-edge(a,b),-edge(b,c),-edge(c,d),-edge(a,d)])

    # Factor the seven red edges into 3 outer edges, a bridge, 3 inner edges.
    # In virtual coordinates the path is a,t,p,j,k,v,u,w, with
    # a<p<k<u<w<v<j<t. Reversing the virtual coordinates gives the reflection.
    for reflected in (False,True):
        def e(i,j):
            return edge(23-j,23-i) if reflected else edge(i,j)
        # O[p,j]: an outer red triple ends at j, its penultimate vertex <= p.
        O = {(p,j):new() for j in range(6,23) for p in range(1,j-4)}
        for p,j in O:
            if (p-1,j) in O: C.append([-O[p-1,j],O[p,j]])
            for a in range(p):
                for t in range(j+1,24):
                    C.append([e(a,t),e(p,t),e(p,j),O[p,j]])
        # I[k,v]: an inner red triple starts at k and lies inside [k,v].
        I = {(k,v):new() for k in range(2,19) for v in range(k+3,22)}
        for k,v in I:
            if (k,v-1) in I: C.append([-I[k,v-1],I[k,v]])
            for u,w in combinations(range(k+1,v),2):
                C.append([e(k,v),e(u,v),e(u,w),I[k,v]])
        for k in range(2,19):
            for j in range(k+4,23):
                C.append([-O[k-1,j],e(k,j),-I[k,j-1]])

    # Necessary local clauses directly from the definitions, to propagate
    # without waiting for midpoint auxiliaries.
    for a in V:
        for rest in combinations(range(a+1,min(a+11,24)),7):
            s = (a,)+rest
            for z in (s,s[::-1]):
                p = [z[i] for i in (0,7,1,6,2,5,3,4)]
                C.append([edge(i,j) for i,j in zip(p,p[1:])])
    return nv,C,B,T

def witness(B,T,model):
    m=set(model)
    r=[1+sum(T[i,k] in m for k in (1,2,3)) for i in V]
    g=[[i for i in V if r[i]==s] for s in (1,2,3,4)]
    raw={ij for ij,b in B.items() if b in m}
    assert all(r[i]<r[j] for i,j in raw)
    uvw=[[''.join('1' if (i,j) in raw else '0' for j in g[s+1])
          for i in g[s]] for s in range(3)]
    # Independently reconstruct from the rank word and three interfaces.
    E=set()
    for s,rows in enumerate(uvw):
        for i,row in zip(g[s],rows,strict=True):
            for j,bit in zip(g[s+1],row,strict=True):
                if bit=='1':
                    assert i<j
                    E.add((i,j))
    E.update((i,j) for i,j in pairs if r[j]-r[i]==2)
    for i in g[0]:
        for j in g[3]:
            if i<j and not any((i,k) in E and (k,l) in E and (l,j) in E
                               for k in g[1] for l in g[2]):
                E.add((i,j))
    assert raw<=E
    red=[0,0]
    perm=(0,7,1,6,2,5,3,4)
    for s in combinations(V,8):
        for f,z in enumerate((s,s[::-1])):
            red[f]+=all((min(z[i],z[j]),max(z[i],z[j])) not in E
                        for i,j in zip(perm,perm[1:]))
    cycles=sum(all(edge in E for edge in ((a,b),(b,c),(c,d),(a,d)))
               for a,b,c,d in combinations(V,4))
    print("INDEPENDENT COUNTS",red,cycles,flush=True)
    assert red==[0,0] and cycles==0
    data=dict(word=r,interfaces=uvw,blue=len(E),red=red,cycles=cycles,
              subsets8=735471,subsets4=10626)
    (root/"witness.json").write_text(json.dumps(data))
    print("WITNESS",json.dumps(data),flush=True)

def solve(name):
    nv,C,B,T=build()
    print(name,"joint CNF, all 35 multiplicities:",nv,len(C),flush=True)
    st=time.monotonic()
    with Solver(name=name,bootstrap_with=C,with_proof=True) as s:
        ans=s.solve()
        print(name,ans,s.accum_stats(),"seconds",round(time.monotonic()-st,2),flush=True)
        if ans:
            witness(B,T,s.get_model())
            return
        trace=s.get_proof() or []
    if not trace or trace[-1].strip()!="0":
        trace.append("0")
    with gzip.open(root/"joint.cnf.gz","wt",compresslevel=2) as w:
        print("p cnf",nv,len(C),file=w)
        for c in C: print(*c,0,file=w)
    with gzip.open(root/(name+".proof.gz"),"wt",compresslevel=2) as w:
        for line in trace: print(line,file=w)
    print("Proof retained",name,len(trace),flush=True)

def check(name):
    _,C,_,_=build()
    n=0
    digest=hashlib.sha256()
    with Minisat22(bootstrap_with=C) as ck, gzip.open(root/(name+".proof.gz"),"rt") as inp:
        for line in inp:
            if line.startswith("d "): continue
            v=list(map(int,line.split()))
            assert v and v[-1]==0 and 0 not in v[:-1]
            c=v[:-1]
            ok,_=ck.propagate(assumptions=[-x for x in c])
            if ok and ck.get_status() is not False:
                print("Non-RUP addition",n,c,flush=True)
                return
            digest.update((" ".join(map(str,v))+"\n").encode())
            n+=1
            if not c: break
            ck.add_clause(c)
        else: raise ValueError("no contradiction")
    result=dict(solver=name,checked_additions=n,sha256=digest.hexdigest())
    (root/"checked.json").write_text(json.dumps(result))
    print("JOINT PROOF CHECKED",result,flush=True)

if __name__=="__main__":
    (solve if sys.argv[1]=="solve" else check)(sys.argv[2])
'''
script = work/"midpoint.py"
script.write_text(src)
start=time.monotonic()
for name,limit in (("g4",105),("cadical195",125)):
    try:
        job=subprocess.run([sys.executable,str(script),"solve",name],timeout=limit)
        print(name,"exit",job.returncode,flush=True)
    except subprocess.TimeoutExpired:
        print(name,"time limit; not an exclusion",flush=True)
    if (work/"witness.json").exists(): break
    if (work/(name+".proof.gz")).exists():
        try:
            subprocess.run([sys.executable,str(script),"check",name],
                           timeout=max(2,275-(time.monotonic()-start)))
        except subprocess.TimeoutExpired:
            print("Check incomplete; proof retained",flush=True)
        break
```
