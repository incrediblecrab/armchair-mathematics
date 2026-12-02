```python
from pathlib import Path
from itertools import combinations
from threading import Timer
from time import monotonic
import hashlib, json, shutil, subprocess, tempfile
from pysat.solvers import Solver

D = Path(tempfile.mkdtemp(prefix="p8c4_checked_", dir=".")).resolve()
print("artifact directory:", D, flush=True)
checker = r'''
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool ok,const char* s){if(!ok)throw runtime_error(s);}
struct RUP {
 int n; vector<int> a,tr; vector<vector<int>> db,w;
 map<vector<int>,vector<int>> ids; bool bad=false;
 RUP(int n):n(n),a(n+1),w(2*n+2){}
 int ix(int l){return 2*abs(l)+(l<0);}
 int val(int l){return l>0?a[l]:-a[-l];}
 bool put(int l){if(val(l))return val(l)>0; a[abs(l)]=l>0?1:-1;tr.push_back(l);return true;}
 bool bcp(size_t h){
  while(h<tr.size()){
   int f=-tr[h++];auto &ws=w[ix(f)];
   for(size_t p=0;p<ws.size();){
    int id=ws[p];auto &c=db[id];
    if(!c.empty()){
     if(c[0]==f)swap(c[0],c[1]);
     require(c[1]==f,"watch");
     if(val(c[0])>0){++p;continue;}
     size_t k=2;while(k<c.size()&&val(c[k])<0)++k;
     if(k==c.size()){if(!put(c[0]))return false;++p;continue;}
     swap(c[k],c[1]); w[ix(c[1])].push_back(id);
    }
    ws[p]=ws.back();ws.pop_back();
   }
  }return true;
 }
 bool check(const vector<int>& c){
  if(bad)return true;
  size_t h=tr.size();bool ok=true;
  for(int l:c)if(!put(-l)){ok=false;break;}
  if(ok)ok=bcp(h);
  while(tr.size()>h){a[abs(tr.back())]=0;tr.pop_back();}
  return !ok;
 }
 void add(vector<int> c){
  if(bad)return;
  for(int l:c)if(val(l)>0)return;
  auto key=c; size_t k=0;
  for(size_t j=0;j<c.size();++j)if(!val(c[j])){swap(c[k],c[j]);++k;}
  if(!k){bad=true;return;}
  if(k==1){size_t h=tr.size();bad=!put(c[0])||!bcp(h);return;}
  int id=db.size();ids[key].push_back(id);
  w[ix(c[0])].push_back(id);w[ix(c[1])].push_back(id);db.push_back(move(c));
 }
 void del(const vector<int>& c){
  auto it=ids.find(c);if(it==ids.end())return;
  auto &v=it->second;vector<int>().swap(db[v.back()]);
  v.pop_back();if(v.empty())ids.erase(it);
 }
 vector<int> parse(const char* p){
  vector<int> c;
  for(;;){char* end;long l=strtol(p,&end,10);require(end!=p,"missing zero");p=end;
   if(!l)break;require(-n<=l&&l<=n,"literal");c.push_back((int)l);}
  while(*p==' '||*p=='\t'||*p=='\r')++p; require(!*p,"trailing data");
  sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());return c;
 }
};
int main(int argc,char** argv){
 require(argc==3,"arguments");ifstream f(argv[1]),p(argv[2]);string s;
 require(bool(getline(f,s)),"header");int n=0,m=0;string tag,fmt;
 istringstream h(s);h>>tag>>fmt>>n>>m;require(tag=="p"&&fmt=="cnf"&&n>0&&m>0,"header");
 RUP r(n);int count=0;while(getline(f,s)){r.add(r.parse(s.c_str()));++count;}require(count==m,"CNF length");
 long long adds=0,dels=0;bool empty=false;
 while(getline(p,s)){
  if(s.empty())continue;bool d=s[0]=='d';auto c=r.parse(s.c_str()+d);
  if(d){r.del(c);++dels;}else{
   require(!empty,"after empty");if(!r.check(c)){cerr<<"invalid addition "<<adds+1<<"\n";return 2;}
   ++adds;empty=c.empty();r.add(move(c));
  }
 }require(empty,"no checked empty clause");
 cout<<"verified RUP additions="<<adds<<" deletions="<<dels<<"\n";
}
'''
(D/"rup.cpp").write_text(checker)
subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                str(D/"rup.cpp"), "-o", str(D/"rup")], check=True)

N = 24
E = {p:t for t,p in enumerate(combinations(range(N),2),1)}
def instance(y):
    f = []
    top = len(E)
    def fresh():
        nonlocal top
        top += 1
        return top
    L,R = {},{}
    for k in range(2,8):
        for d in range(k-1,N):
            for i in range(N-d):
                j=i+d
                l=L[k,i,j]=fresh()
                r=R[k,i,j]=fresh()
                b=E[i,j]
                if k==2:
                    f.extend(([b,l],[b,r]))
                else:
                    f.extend(([b,-R[k-1,i+1,j],l],[b,-L[k-1,i,j-1],r]))
                    f.extend(([-l,L[k-1,i,j]],[-r,R[k-1,i,j]]))
                if d>=k:
                    f.extend(([-L[k,i,j-1],l],[-R[k,i+1,j],r]))
    for i,j in E:
        if j-i>=7:
            f.extend(([E[i,j],-R[7,i+1,j]],[E[i,j],-L[7,i,j-1]]))
    for i,k in E:
        if k-i<2:
            continue
        t=fresh()
        for j in range(i+1,k):
            f.append([-E[i,j],-E[j,k],t])
        for h in range(i):
            f.append([-t,-E[h,i],-E[h,k]])
        for h in range(k+1,N):
            f.append([-t,-E[i,h],-E[k,h]])
    left,right=[],[]
    for u in range(1,y):
        t=fresh()
        left.append(t)
        f.extend(([-t,E[u,y]],[-t]+[E[x,u] for x in range(u)]))
    for v in range(y+1,N-1):
        t=fresh()
        right.append(t)
        f.extend(([-t,E[y,v]],[-t]+[E[v,z] for z in range(v+1,N)]))
    f.extend((left,right))
    assert (top,len(f))==(3212,13104)
    return top,f

def certify(y,model):
    positive={x for x in model if x>0}
    blue={e for e,t in E.items() if t in positive}
    def B(i,j): return tuple(sorted((i,j))) in blue
    path=(0,7,1,6,2,5,3,4)
    edges=list(zip(path,path[1:]))
    direct=reflected=cycles=n8=n4=0
    for s in combinations(range(N),8):
        n8+=1
        direct+=all(not B(s[i],s[j]) for i,j in edges)
        reflected+=all(not B(s[7-i],s[7-j]) for i,j in edges)
    for a,b,c,d in combinations(range(N),4):
        n4+=1
        cycles+=B(a,b) and B(b,c) and B(c,d) and B(a,d)
    anchor=next((x,u,y,v,z) for x,u in combinations(range(y),2)
                for v,z in combinations(range(y+1,N),2)
                if B(x,u) and B(u,y) and B(y,v) and B(v,z))
    assert (n8,n4,direct,reflected,cycles)==(735471,10626,0,0,0)
    data=dict(anchor=anchor,lex_blue_bits=''.join(str(int(e in blue)) for e in E),
              eight_subsets=n8,four_subsets=n4,counts=[direct,reflected,cycles])
    (D/"coloring.json").write_text(json.dumps(data))
    print("CERTIFIED SAT",data,flush=True)

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def run(y,limit):
    top,clauses=instance(y)
    cnf=D/f"y{y:02}.cnf"
    proof=D/f"y{y:02}.drup"
    with cnf.open("w") as f:
        print("p cnf",top,len(clauses),file=f)
        for c in clauses:
            print(*c,0,file=f)
    t0=monotonic()
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as s:
        timer=Timer(limit,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("solve",y,ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t0,2),flush=True)
        if ans is True:
            certify(y,s.get_model())
        if ans is not False:
            return ans
        raw=getattr(s.solver,"prfile",None)
        if raw is not None:
            raw.seek(0)
        if raw is not None and raw.read(1) in b"d-0123456789":
            raw.seek(0)
            with proof.open("wb") as out:
                shutil.copyfileobj(raw,out,1024*1024)
        else:
            with proof.open("w") as out:
                for line in s.get_proof():
                    print(line,file=out)
    chk=subprocess.run([str(D/"rup"),str(cnf),str(proof)],check=True,
                       capture_output=True,text=True).stdout.strip()
    rec=dict(y=y,check=chk,cnf_sha256=sha(cnf),proof_sha256=sha(proof))
    (D/f"y{y:02}.verified.json").write_text(json.dumps(rec))
    print(rec,"total_seconds",round(monotonic()-t0,2),flush=True)
    return False

start=monotonic()
for y,limit in [(2,12),(3,24),(4,24),(5,47),(6,95),(7,75)]:
    left=270-(monotonic()-start)
    if left<20 or run(y,min(limit,left-15)) is True:
        break
```
