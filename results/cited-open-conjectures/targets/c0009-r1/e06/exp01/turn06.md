```python
from itertools import combinations
from pathlib import Path
from threading import Timer
from time import monotonic
import hashlib, json, shutil, subprocess, tempfile
from pysat.solvers import Solver

start = monotonic()
D = Path(tempfile.mkdtemp(prefix="p8c4_y09_", dir=".")).resolve()
print("work", D, flush=True)
trim = shutil.which("drat-trim")
if not trim:
    cpp = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
void need(bool x,const char*s){if(!x)throw runtime_error(s);}
struct Watch{int id,block;};
struct Checker{
 int n; vector<signed char> a; vector<int> trail; vector<vector<int>> db;
 vector<vector<Watch>> w; unordered_multimap<uint64_t,int> ids; bool bad=false;
 Checker(int n):n(n),a(n+1),w(2*n+2){}
 int ix(int l){return 2*abs(l)+(l<0);}
 int val(int l){return l>0?a[l]:-a[-l];}
 bool put(int l){if(val(l))return val(l)>0;a[abs(l)]=l>0?1:-1;trail.push_back(l);return true;}
 bool bcp(size_t h){
  while(h<trail.size()){
   int f=-trail[h++];auto &ws=w[ix(f)];
   for(size_t p=0;p<ws.size();){
    Watch e=ws[p];if(val(e.block)>0){++p;continue;}
    auto &c=db[e.id];
    if(!c.empty()){
     if(c[0]==f)swap(c[0],c[1]);need(c[1]==f,"watch");
     int b=c[0];ws[p].block=b;
     if(val(b)>0){++p;continue;}
     size_t k=2;while(k<c.size()&&val(c[k])<0)++k;
     if(k==c.size()){if(!put(b))return false;++p;continue;}
     swap(c[k],c[1]);w[ix(c[1])].push_back({e.id,b});
    }
    ws[p]=ws.back();ws.pop_back();
   }
  }return true;
 }
 bool rup(const vector<int>&c){
  if(bad)return true;size_t h=trail.size();bool ok=true;
  for(int l:c)if(!put(-l)){ok=false;break;}
  if(ok)ok=bcp(h);
  while(trail.size()>h){a[abs(trail.back())]=0;trail.pop_back();}return !ok;
 }
 uint64_t key(const vector<int>&c){
  uint64_t h=0;
  for(int l:c){uint64_t x=ix(l)+UINT64_C(0x9e3779b97f4a7c15);
   x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
   x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);h+=x^(x>>31);}
  return h;
 }
 void add(vector<int> c){
  if(bad)return;for(int l:c)if(val(l)>0)return;
  size_t k=0;for(size_t j=0;j<c.size();++j)if(!val(c[j])){swap(c[k],c[j]);++k;}
  if(!k){bad=true;return;}if(k==1){size_t h=trail.size();bad=!put(c[0])||!bcp(h);return;}
  int id=db.size();ids.emplace(key(c),id);w[ix(c[0])].push_back({id,c[1]});
  w[ix(c[1])].push_back({id,c[0]});db.push_back(move(c));
 }
 void del(const vector<int>&c){
  auto range=ids.equal_range(key(c));
  for(auto p=range.first;p!=range.second;++p){auto&old=db[p->second];
   if(old.size()==c.size()&&is_permutation(c.begin(),c.end(),old.begin())){
    vector<int>().swap(old);ids.erase(p);return;}
  }
 }
 vector<int> parse(const char*p){
  vector<int> c;
  for(;;){while(*p==' '||*p=='\t')++p;bool neg=*p=='-';if(neg)++p;
   need(*p>='0'&&*p<='9',"integer");int l=0;
   while(*p>='0'&&*p<='9'){l=l*10+(*p++-'0');need(l<=n,"literal");}
   if(!l)break;c.push_back(neg?-l:l);}
  while(*p==' '||*p=='\t'||*p=='\r')++p;need(!*p,"trailing input");
  return c;
 }
};
int main(int argc,char**argv){
 need(argc==3,"args");ifstream f(argv[1]),p(argv[2]);string s;int n=0,m=0;
 need(bool(getline(f,s))&&sscanf(s.c_str(),"p cnf %d %d",&n,&m)==2&&n>0&&m>0,"header");
 Checker ck(n);int orig=0;while(getline(f,s)){ck.add(ck.parse(s.c_str()));++orig;}need(orig==m,"length");
 long long adds=0,dels=0;bool empty=false;
 while(getline(p,s)){if(s.empty())continue;bool d=s[0]=='d';auto c=ck.parse(s.c_str()+d);
  if(d){ck.del(c);++dels;}else{need(!empty,"after empty");if(!ck.rup(c)){
   cerr<<"failed addition "<<adds+1<<"\n";return 2;}++adds;empty=c.empty();ck.add(move(c));}}
 need(empty,"no checked empty clause");cout<<"verified RUP "<<adds<<" additions "<<dels<<" deletions\n";
}
'''
    (D/"rup.cpp").write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    str(D/"rup.cpp"), "-o", str(D/"rup")], check=True)

N = 24
E = {p:t for t,p in enumerate(combinations(range(N),2),1)}
def instance(y):
    f=[]; top=len(E)
    def new():
        nonlocal top
        top+=1
        return top
    L,R={},{}
    for k in range(2,8):
        for d in range(k-1,N):
            for i in range(N-d):
                j=i+d
                l=L[k,i,j]=new(); r=R[k,i,j]=new(); b=E[i,j]
                if k==2: f.extend(([b,l],[b,r]))
                else:
                    f.extend(([b,-R[k-1,i+1,j],l],[b,-L[k-1,i,j-1],r],
                              [-l,L[k-1,i,j]],[-r,R[k-1,i,j]]))
                if d>=k: f.extend(([-L[k,i,j-1],l],[-R[k,i+1,j],r]))
    for i,j in E:
        if j-i>=7: f.extend(([E[i,j],-R[7,i+1,j]],[E[i,j],-L[7,i,j-1]]))
    for i,k in E:
        if k-i<2: continue
        t=new()
        for j in range(i+1,k): f.append([-E[i,j],-E[j,k],t])
        for h in range(i): f.append([-t,-E[h,i],-E[h,k]])
        for h in range(k+1,N): f.append([-t,-E[i,h],-E[k,h]])
    incoming=[new() for _ in range(N)]
    outgoing=[new() for _ in range(N)]
    for i in range(N):
        pred=[E[h,i] for h in range(i)]
        succ=[E[i,h] for h in range(i+1,N)]
        f.extend([[-b,incoming[i]] for b in pred]+[[-incoming[i]]+pred])
        f.extend([[-b,outgoing[i]] for b in succ]+[[-outgoing[i]]+succ])
    for h in sorted({k for i in range(2,y) for k in (i,23-i)}):
        s=new()
        for u in range(1,h): f.append([-incoming[u],-E[u,h],s])
        for v in range(h+1,23): f.append([-outgoing[v],-E[h,v],-s])
    left=[]; right=[]
    for u in range(1,y):
        t=new(); left.append(t); f.extend(([-t,E[u,y]],[-t,incoming[u]]))
    for v in range(y+1,23):
        t=new(); right.append(t); f.extend(([-t,E[y,v]],[-t,outgoing[v]]))
    f.extend((left,right))
    return top,f

def certify(y,model):
    positive={l for l in model if l>0}
    blue={e for e,l in E.items() if l in positive}
    B=[[False]*N for _ in range(N)]
    for i,j in blue: B[i][j]=B[j][i]=True
    path=(0,7,1,6,2,5,3,4); edges=list(zip(path,path[1:]))
    direct=reflected=cycles=n8=n4=0
    for s in combinations(range(N),8):
        n8+=1
        direct+=all(not B[s[i]][s[j]] for i,j in edges)
        reflected+=all(not B[s[7-i]][s[7-j]] for i,j in edges)
    for a,b,c,d in combinations(range(N),4):
        n4+=1; cycles+=B[a][b] and B[b][c] and B[c][d] and B[a][d]
    anchor=next((x,u,y,v,z) for x,u in combinations(range(y),2)
                for v,z in combinations(range(y+1,N),2)
                if B[x][u] and B[u][y] and B[y][v] and B[v][z])
    assert (n8,n4,direct,reflected,cycles)==(735471,10626,0,0,0)
    rec=dict(y=y,anchor=anchor,lex_blue_bits=''.join(str(int(e in blue)) for e in E),
             eight_subsets=n8,four_subsets=n4,counts=[direct,reflected,cycles])
    (D/"coloring.json").write_text(json.dumps(rec))
    print("CERTIFIED SAT",rec,flush=True)

def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def run(y,limit):
    top,f=instance(y); base=D/f"y{y:02d}"
    cnf=base.with_suffix(".cnf"); proof=base.with_suffix(".drup")
    with cnf.open("w") as out:
        print("p cnf",top,len(f),file=out)
        for c in f: print(*c,0,file=out)
    t0=monotonic()
    with Solver(name="g4",bootstrap_with=f,with_proof=True) as s:
        timer=Timer(limit,s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print("solve",y,ans,"vars",top,"clauses",len(f),"conflicts",
              s.accum_stats()["conflicts"],"seconds",round(monotonic()-t0,2),flush=True)
        if ans is True: certify(y,s.get_model())
        if ans is not False: return ans
        raw=s.solver.prfile; raw.seek(0)
        first=raw.read(1); assert first and first in b"d-0123456789"
        raw.seek(0)
        with proof.open("wb") as out: shutil.copyfileobj(raw,out,2**20)
    if trim:
        res=subprocess.run([trim,str(cnf),str(proof)],capture_output=True,text=True)
        assert res.returncode==0 and "s VERIFIED" in res.stdout, res.stdout[-1000:]
        verified=[line for line in res.stdout.splitlines()
                  if "core" in line or "VERIFIED" in line]
    else:
        verified=subprocess.run([str(D/"rup"),str(cnf),str(proof)],check=True,
                                capture_output=True,text=True).stdout.strip()
    rec=dict(y=y,earlier_exclusions=list(range(2,y)),reflected_exclusions=True,
             check=verified,cnf_sha256=sha(cnf),proof_sha256=sha(proof))
    base.with_suffix(".verified.json").write_text(json.dumps(rec))
    print(rec,"total_seconds",round(monotonic()-t0,2),flush=True)
    return False

# The induction through 8 has checked proofs. Advance only after checking
# the preceding midpoint, never on a solver status alone.
for y in (9,10,11):
    left=290-(monotonic()-start)
    if left<35 or run(y,min(115,left*0.52)) is not False:
        break
```
