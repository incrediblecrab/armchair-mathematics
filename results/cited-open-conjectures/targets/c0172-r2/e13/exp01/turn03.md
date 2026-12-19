```python
from pathlib import Path
from collections import Counter
from itertools import combinations
import re, subprocess, time
from pysat.solvers import Minisat22

p = Path("/tmp/indepwheel_4aycwz8q")
s = (p/"w.cpp").read_text()
needle = "hist[count]++;if(count==1)"
assert s.count(needle) == 1
s = s.replace(needle, '''if(count<=1){cout<<"REP "<<(unlim?-1:h)<<" "<<(count?words[last]:"EMPTY")<<" ";showtree(n);cout<<endl;}
     hist[count]++;if(count==1)''')
(p/"verify.cpp").write_text(s)
subprocess.run(["g++","-std=c++17","-O3",str(p/"verify.cpp"),"-o",str(p/"verify")],check=True)
W = re.findall(r'"([0-3]{8})"',s)
assert len(W)==len(set(W))==32
left = [tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
lm = [f for f in left if f not in [(0,8,9),(7,8,9)]]
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

def rebuild(tree):
    leaves = re.findall(r'E([0-8])([0-8])',tree)
    raw = [int(a) for a,b in leaves] + [int(leaves[-1][1])]
    assert all(int(b)==v for (a,b),v in zip(leaves,raw[1:]))
    assert raw == list(range(1,8))+[8]*(len(raw)-8)+[0]
    bd = list(range(1,8))+list(range(10,10+len(raw)-8))+[0]
    new = max(9,max(bd))+1
    pos=0
    toks=iter(re.findall(r'E[0-8][0-8]|[THSC]\*?|[(),]',tree))
    fs=[]; ms=[]; hs=[]
    def face(f,m):
        assert len(set(f))==3
        fs.append(f)
        if m: ms.append(f)
    def parse(h=None):
        nonlocal pos,new
        op=next(toks)
        if op[0]=='E':
            assert op=='E'+str(raw[pos])+str(raw[pos+1])
            pos+=1
            return bd[pos-1],bd[pos]
        assert next(toks)=='('
        if op[0]=='H':
            z=new; new+=1; hs.append(z)
            x,y=parse(z)
            face((x,y,z),op.endswith('*'))
        elif op[0]=='S':
            assert h in hs
            x,y=parse()
            face((x,y,h),op.endswith('*'))
        else:
            assert op in ('C','T','T*')
            x,k=parse(h)
            assert next(toks)==','
            k2,y=parse(h)
            assert k2==k
            if op!='C': face((x,k,y),op.endswith('*'))
        assert next(toks)==')'
        return x,y
    assert parse()==(1,0) and next(toks,None) is None and pos==len(leaves)
    er=edges(fs)
    assert edges(left)&er=={(i,i+1) for i in range(7)}
    assert all(e not in er for e in combinations(hs,2))
    assert len(fs)==len(bd)-2+2*len(hs)
    return bd,hs,fs,ms

def verify(tree,expected,budget):
    bd,hs,fs,ms=rebuild(tree)
    assert budget<0 or len(hs)==budget
    n=max(max(f) for f in fs+left)+1
    ns=[set() for _ in range(n+len(ms)+len(lm))]
    for a,b in edges(fs+left):
        ns[a].add(b);ns[b].add(a)
    for z,f in enumerate(lm+ms,n):
        ns[z].update(f)
        for v in f: ns[v].add(z)
    def var(v,c): return 4*v+c+1
    cnf=[]
    for v,N in enumerate(ns):
        row=[var(v,c) for c in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
        t=min(3,len(N))
        for forbidden in combinations(range(4),t-1):
            cnf.append([var(u,c) for u in N for c in range(4) if c not in forbidden])
    got=[]
    win=None
    with Minisat22(bootstrap_with=cnf) as solver:
        for w in W:
            if solver.solve(assumptions=[var(v,int(c)) for v,c in enumerate(w)]):
                got.append(w)
                model=set(solver.get_model())
                win=[next(c for c in range(4) if var(v,c) in model) for v in range(len(ns))]
                assert all(len({win[u] for u in N})>=min(3,len(N)) for N in ns)
        if expected=="EMPTY":
            print("EMPTY unrestricted SAT?",solver.solve(),"tree",tree,flush=True)
    assert got==([] if expected=="EMPTY" else [expected]), (got,expected,tree)
    return len(ns),bd,hs,fs,ms,win

for mode in [-1,2]:
    start=time.monotonic()
    try:
        r=subprocess.run([str(p/"verify"),str(mode)],capture_output=True,text=True,timeout=155)
    except subprocess.TimeoutExpired as e:
        print("TIME LIMIT",mode,(e.stdout or b"").decode()[-1800:],flush=True)
        break
    r.check_returncode()
    rows=[]
    for line in r.stdout.splitlines():
        if line.startswith("REP "):
            _,h,w,tr=line.split()
            rows.append((int(h),w,tr))
        elif not line.startswith("first-word"):
            print(line,flush=True)
    stats=Counter()
    examples=[]
    for h,w,tr in rows:
        n,bd,hs,fs,ms,win=verify(tr,w,h)
        stats[h,len(hs)]+=1
        if len(hs)==2 and w!="EMPTY":
            examples.append((n,w,bd,hs,fs,ms,win))
    print("mode",mode,"independent SAT replays",len(rows)*32,
          "accepted by (budget,actual hubs)",sorted(stats.items()),
          "elapsed",round(time.monotonic()-start,2),flush=True)
    if examples:
        print("smallest reconstructed exact-two singleton (n,word,boundary,hubs,faces,marked,full coloring)",min(examples),flush=True)
```
