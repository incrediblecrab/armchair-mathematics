```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from shutil import which
import subprocess
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V,2))
E = {p:j for j,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
eligible = [10,13,14,15,16,17,18,19,20]
live = (16,48,80)
order = (0,8,1,7,2,6,3,5,4)
def edge(a,b):
    return E[min(a,b),max(a,b)]
def direct(s):
    q = [s[j] for j in order]
    return tuple(edge(x,y) for x,y in zip(q,q[1:]))

extra = []
for k in (6,7):
    for S in combinations(range(7),k):
        for O in combinations(range(7,28),9-k):
            t = S+O
            u = tuple(27-j for j in reversed(t))
            extra.extend(direct(h) for h in (t,t[::-1],u,u[::-1]))
cycles = [(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
          for a,b,c,d in combinations(V,4)]

def instance(left,right):
    units = [E[p] if j in eligible and mask>>eligible.index(j)&1 else -E[p]
             for end,mask in ((L,left),(R,right)) for j,p in enumerate(end)]
    fixed = set(units)
    T = 10**8
    nv = len(E)
    cs = set()
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def simp(x):
        return T if x in fixed else -T if -x in fixed else x
    def add(*c):
        s = {simp(x) for x in c}
        if T not in s and not any(-x in s for x in s):
            cs.add(tuple(sorted(s-{-T})))

    arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
    for a,b,c in combinations(V,3):
        for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                        ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],d*arc[p])
    for c in cycles:
        if any(-x in fixed for x in c):
            add(*c)
    for c in extra:
        if sum(-x in fixed for x in c)>=3:
            add(*c)

    @cache
    def product(x,y):
        if -T in (x,y) or x==-y: return -T
        if x==T or x==y: return y
        if y==T: return x
        z=fresh()
        add(-z,x)
        add(-z,y)
        add(z,-x,-y)
        return z

    @cache
    def ext(s,r,t):
        if s==T or r==-T or t==-T: return s
        if s==-T: return product(r,t)
        if s==r or s==t: return s
        if r==T and t==T: return T
        z=fresh()
        add(-s,z)
        add(-r,-t,z)
        add(-z,s,r)
        add(-z,s,t)
        return z

    @cache
    def I(u,v,k):
        if not k: return T
        if abs(u-v)-1<k: return -T
        w=u+(1 if u<v else -1)
        z=ext(I(w,v,k),simp(-edge(v,w)),I(v,w,k-1))
        if k>1: add(-z,I(u,v,k-1))
        return z
    @cache
    def O(u,v,k):
        if not k: return T
        cap=min(2*(27-v),2*u+1) if u<v else min(2*v,2*(27-u)+1)
        if k>cap: return -T
        w=v+(1 if u<v else -1)
        z=ext(O(u,w,k),simp(-edge(w,u)),O(w,u,k-1))
        if k>1: add(-z,O(u,v,k-1))
        return z
    for (a,b),e in E.items():
        wits=set()
        for u,v in ((a,b),(b,a)):
            for k in range(8):
                x,y=O(u,v,k),I(u,v,7-k)
                if -T in (x,y): continue
                add(e,-x,-y)
                if -e not in fixed:
                    wits.add(product(x,y))
        if -e not in fixed:
            add(-e,*sorted(wits))

    # For equal profiles only, reflection acts within the instance.
    if left==right:
        same=T
        comparisons=0
        for (u,v),x in E.items():
            y=edge(27-v,27-u)
            if x>=y or abs(simp(x))==T: continue
            add(-same,-x,y)
            z=fresh()
            add(-same,x,y,z)
            add(-same,-x,-y,z)
            same=z
            comparisons+=1
            if comparisons==24: break
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv

# Standalone watched-literal RUP checker. Original clauses are never
# deleted; learned deletions are optional for soundness. Only checked
# clauses may enter the database, and success requires a root conflict.
cpp = r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Check {
  vector<signed char> val;
  vector<vector<int>> watch,db;
  vector<int> trail;
  unordered_map<string,int> ids;
  size_t head=0;
  bool bad=false;
  Check(int n): val(2*n+2),watch(2*n+2) {}
  int lit(int x){return 2*abs(x)+(x<0);}
  bool put(int x){
    if(val[x])return val[x]>0;
    val[x]=1;val[x^1]=-1;trail.push_back(x);return true;
  }
  bool prop(){
    while(head<trail.size()){
      int f=trail[head++]^1;
      auto &ws=watch[f];
      for(size_t i=0;i<ws.size();){
        int id=ws[i];auto &c=db[id];
        if(c.empty()){ws[i]=ws.back();ws.pop_back();continue;}
        if(c[0]!=f)swap(c[0],c[1]);
        if(c[0]!=f)abort();
        if(val[c[1]]>0){++i;continue;}
        size_t j=2;
        while(j<c.size()&&val[c[j]]<0)++j;
        if(j<c.size()){
          swap(c[0],c[j]);watch[c[0]].push_back(id);
          ws[i]=ws.back();ws.pop_back();
        }else{
          if(!put(c[1]))return false;
          ++i;
        }
      }
    }
    return true;
  }
  string key(const vector<int>& a){
    auto b=a;sort(b.begin(),b.end());
    return b.empty()?string():string((const char*)b.data(),b.size()*sizeof(int));
  }
  void del(const vector<int>& a){
    auto it=ids.find(key(a));
    if(it!=ids.end()){db[it->second].clear();ids.erase(it);}
  }
  void insert(const vector<int>& a,bool learned){
    if(bad)return;
    vector<int> c;
    for(int s:a){
      int x=lit(s);
      if(val[x]>0)return;
      if(!val[x])c.push_back(x);
    }
    sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
    for(size_t i=1;i<c.size();++i)if(c[i]==(c[i-1]^1))return;
    if(c.empty()){bad=true;return;}
    if(c.size()==1){bad=!put(c[0])||!prop();return;}
    int id=db.size();
    watch[c[0]].push_back(id);watch[c[1]].push_back(id);db.push_back(move(c));
    if(learned)ids[key(a)]=id;
  }
  bool rup(const vector<int>& a){
    if(bad)return true;
    size_t root=trail.size();
    bool ok=true;
    for(int s:a)if(!put(lit(-s))){ok=false;break;}
    if(ok)ok=prop();
    while(trail.size()>root){
      int x=trail.back();trail.pop_back();val[x]=val[x^1]=0;
    }
    head=root;
    return !ok;
  }
};
int main(int argc,char** argv){
  ifstream f(argv[1]);int n,nc;
  if(!(f>>n>>nc))return 2;
  Check ck(n);vector<int>a;int x;
  for(int j=0;j<nc;++j){
    a.clear();while(f>>x&&x){if(abs(x)>n)return 3;a.push_back(x);}
    if(!f)return 4;
    ck.insert(a,false);
  }
  string line;long long steps=0;
  while(getline(cin,line)){
    const char*p=line.c_str();while(*p==' '||*p=='\t')++p;
    if(!*p)continue;
    bool deletion=(*p=='d');if(deletion)++p;
    a.clear();
    for(;;){
      char*z;long v=strtol(p,&z,10);
      if(p==z||v>n||v< -n)return 5;
      p=z;if(!v)break;a.push_back((int)v);
    }
    if(deletion){ck.del(a);continue;}
    if(!ck.rup(a))return 6;
    ++steps;
    if(a.empty()){cout<<steps<<"\n";return 0;}
    ck.insert(a,true);
  }
  if(!ck.rup({}))return 7;
  cout<<(steps+1)<<"\n";return 0;
}
'''

def pycheck(cs,f,deadline):
    f.seek(0)
    steps=0
    with Minisat22() as v:
        ok=True
        for c in cs:
            if ok: ok=v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w=line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c=list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return None
            steps+=1
            if not c: return steps
            if steps%8192==0 and monotonic()>deadline: return None
            if ok: ok=v.add_clause(c,no_return=False)

def census(model,units):
    pos={x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B=[[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9+=1
        if not B[a][i]:
            F+=not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                    B[g][d] or B[d][f] or B[f][e])
            G+=not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                    B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4+=1
        C+=B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=[]
todo=((48,80),(80,80),(48,48),(16,80),(16,48),(16,16))
assert {tuple(sorted(p)) for p in todo}=={(a,b) for a in live for b in live if a<=b}
with TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    exe=tmp/"rup"
    compiler=which("g++") or which("clang++")
    native=False
    if compiler:
        src=tmp/"rup.cpp"
        src.write_text(cpp)
        r=subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",str(exe)],
                         capture_output=True,timeout=25)
        native=r.returncode==0
        if not native: print("compiler diagnostic:",r.stderr[:300],flush=True)
    if native:
        # Positive and negative controls for non-root and root RUP.
        cn=tmp/"control"
        cn.write_text("2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
        assert subprocess.run([exe,cn],input=b"1 0\n0\n",capture_output=True).stdout==b"2\n"
        assert subprocess.run([exe,cn],input=b"0\n",capture_output=True).returncode!=0
        cn.write_text("2 1\n1 2 0\n")
        assert subprocess.run([exe,cn],input=b"1 0\n0\n",capture_output=True).returncode!=0
    print("branch 16, right pivot also blue: six unordered normalized pairs;",
          "native independent RUP checker",native,flush=True)
    for j,(a,b) in enumerate(todo):
        cs,units,nv=instance(a,b)
        sec=min(52,max(0,(start+248-monotonic())/(len(todo)-j)))
        if sec<2: break
        print("normalized pair",a,b,"variables",nv,"clauses",len(cs),flush=True)
        with Glucose4(bootstrap_with=cs,with_proof=True) as g:
            t=Timer(sec,g.interrupt)
            t.start()
            try:
                ans=g.solve_limited(expect_interrupt=True)
            finally:
                t.cancel()
                t.join()
                g.clear_interrupt()
            if ans is True:
                census(g.get_model(),units)
                break
            if ans is None:
                print("unresolved",a,b,"conflicts",g.accum_stats()["conflicts"],flush=True)
                continue
            f=g.prfile
            steps=None
            if native:
                cn=tmp/"branch"
                with cn.open("w") as out:
                    print(nv,len(cs),file=out)
                    for c in cs: print(*c,0,file=out)
                f.seek(0)
                try:
                    r=subprocess.run([exe,cn],stdin=f,capture_output=True,
                                     timeout=max(1,start+278-monotonic()))
                    if r.returncode==0:
                        steps=int(r.stdout)
                    else:
                        print("RUP checker rejected, status",r.returncode,flush=True)
                except subprocess.TimeoutExpired:
                    print("proof checker timeout",flush=True)
            else:
                steps=pycheck(cs,f,start+278)
            if steps is not None:
                h=sha256()
                cnt=0
                f.seek(0)
                for line in chain(f,(b"0\n",)):
                    w=line.split()
                    if not w or w[0]==b"d": continue
                    cnt+=1
                    h.update(b" ".join(w)+b"\n")
                    if w==[b"0"]: break
                assert cnt==steps
                checked.append((a,b))
                print("checked normalized pair",a,b,"RUP",steps,h.hexdigest(),flush=True)
            else:
                print("unresolved proof",a,b,flush=True)
print("new checked pairs",checked,"both-pivots-blue subcase closed:",
      len(checked)==6,flush=True)
```
