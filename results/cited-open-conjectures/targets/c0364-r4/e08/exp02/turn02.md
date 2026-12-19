```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import shutil, subprocess

w = Path("/tmp/lr_ballot_5442gyha")
old = (w/"probe.cpp").read_text().split("int main(")[0]
old = old.replace("bool fixed=false", "int cap=1; bool fixed=false").replace(
    "return fixed && stopFirst;", "return fixed && stopFirst && int(saved.size())>=cap;")

# Generate the classical rank-7 Horn inequalities, using the LR rule in
# each smaller Grassmannian. Subset positions are zero-based.
def positive(a, b, d):
    if any(x > y for x,y in zip(a,d)) or sum(a)+sum(b)!=sum(d):
        return False
    cells=[(i,j) for i in range(len(d)) for j in range(d[i]-1,a[i]-1,-1)]
    tab={}
    used=[0]*len(b)
    def visit(p):
        if p==len(cells): return True
        i,j=cells[p]
        for x in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1
            tab[i,j]=x
            ok=visit(p+1)
            del tab[i,j]
            used[x]-=1
            if ok: return True
        return False
    return visit(0)

horn=[]
for k in range(1,7):
    parts={}
    for s in combinations(range(7),k):
        parts[sum(1<<j for j in s)]=tuple(s[i]-i for i in reversed(range(k)))
    for i,a in parts.items():
        for j,b in parts.items():
            for h,d in parts.items():
                if positive(a,b,d): horn.append((i,j,h))
(w/"horn7.txt").write_text("".join(f"{i} {j} {k}\n" for i,j,k in horn))
print("Horn inequalities:",len(horn),flush=True)

code = r'''
#include <fstream>
#include <map>
#include <string>
struct Horn {int I,J,K,id;};
using V=array<int,5>;
struct Sweep {
 vector<Horn> horns;
 vector<V> weights;
 Search e;
 V lo{},width{},v{};
 int m[8]{},u[128]{},leftpart[128]{},rightpart[128]{};
 vector<pair<int,int>> active;
 vector<int> rhs;
 long long mus=0,eligible=0,minima=0,checks=0,below=0,shapes=0;
 int t,first4=0;
 void read(const char *file) {
   ifstream f(file); int i,j,k;
   map<V,int> groups;
   while(f>>i>>j>>k) {
     V a{};
     for(int z=0;z<5;++z) {
       int mask=(1<<(2+z))-1;
       a[z]=__builtin_popcount(i&mask)-__builtin_popcount(k&mask);
       if(a[z]<0) abort();
     }
     if(!groups.count(a)) {groups[a]=weights.size();weights.push_back(a);}
     horns.push_back({i,j,k,groups.at(a)});
   }
   if(horns.empty()) abort();
   rhs.resize(weights.size());
 }
 void setup() {
   int l[7]{},n[7]{};
   for(int z=4;z>=0;--z) {
     lo[z]=max(0,e.s.r[z+3]-e.s.r[z+2]);
     width[z]=e.s.r[z+3]-lo[z];
     l[z+1]=l[z+2]+2*lo[z];
   }
   l[0]=l[1];
   for(int i=0;i<7;++i) n[i]=l[i]+(i<2?2*t+1:2*e.s.r[i+1]);
   for(int mask=1;mask<128;++mask) {
     int bit=__builtin_ctz(mask), prev=mask&(mask-1);
     leftpart[mask]=leftpart[prev]+l[bit];
     rightpart[mask]=rightpart[prev]+n[bit];
   }
 }
 bool fits(const V &d) const {
   for(auto [id,b]:active) {
     int s=0;for(int z=0;z<5;++z)s+=d[z]*weights[id][z];
     if(s<b)return false;
   }
   return true;
 }
 void minimum() {
   for(int z=0;z<5;++z) if(v[z]) {
     --v[z];bool ok=fits(v);++v[z];if(ok)return;
   }
   ++minima;
   for(int z=0;z<5;++z)e.s.g[z+2]=lo[z]+v[z];
   e.init(1);e.fixed=e.stopFirst=true;e.cap=4;
   copy(m,m+8,e.mu);
   e.rows(0);
   int n=e.saved.size();
   if(n<4 || !first4 || minima%4093==0) {
     K k=0;for(int j=7;j>=0;--j)k=(k<<6)|m[j];
     e.cap=1;
     if(!e.planted(k)){cerr<<"Horn-positive failed direct planted test\n";abort();}
     ++checks;
     if(n<4 || !first4) {
       auto witness=e.saved[0];
       cout<<(n==4?"base_at_least_four ":"small_base ")<<flush;
       e.print(k,n,witness);first4=1;
     }
     if(n<4) ++below;
   }
 }
 void grid(int z) {
   if(fits(v)) {minimum();return;}
   if(z==5)return;
   V hi=v;
   for(int j=z;j<5;++j) hi[j]=width[j];
   if(!fits(hi))return;
   for(v[z]=0;v[z]<=width[z];++v[z]) grid(z+1);
   v[z]=0;
 }
 void content() {
   ++mus;
   for(int mask=1;mask<128;++mask) {
     int bit=__builtin_ctz(mask);
     u[mask]=u[mask&(mask-1)]+2*m[bit];
   }
   fill(rhs.begin(),rhs.end(),0);
   for(auto h:horns) {
     int b=rightpart[h.K]-leftpart[h.I]-u[h.J];
     if(b>0) rhs[h.id]=max(rhs[h.id],(b+1)/2);
   }
   active.clear();
   for(int id=0;id<int(rhs.size());++id) if(rhs[id]) {
     int s=0;for(int z=0;z<5;++z)s+=width[z]*weights[id][z];
     if(s<rhs[id])return;
     active.push_back({id,rhs[id]});
   }
   ++eligible;v.fill(0);grid(0);
 }
 void partitions(int j,int rem,int bound) {
   if(j==7) {if(!rem)content();return;}
   for(int a=max((rem+6-j)/(7-j),j<2?t+1:0);a<=min(rem,bound);++a) {
     m[j]=a;partitions(j+1,rem-a,a);
   }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 Sweep x;x.read(argv[1]);int R=atoi(argv[2]),seconds=atoi(argv[3]);
 vector<array<int,6>> jobs;
 for(int t=2;t<=6;++t)for(int a=1;a<=R;++a)for(int b=1;b<=R;++b)
 for(int c=1;c<=R;++c)for(int d=1;d<=R;++d)for(int f=1;f<=R;++f)
 jobs.push_back({t,a,b,c,d,f});
 stable_sort(jobs.begin(),jobs.end(),[](auto a,auto b){
   return *max_element(a.begin()+1,a.end())<*max_element(b.begin()+1,b.end());});
 auto start=chrono::steady_clock::now();int last=0;
 auto stats=[&](){cout<<"jobs="<<x.shapes<<" candidate_contents="<<x.mus
 <<" plantable_contents="<<x.eligible<<" minimal_profiles="<<x.minima
 <<" checked_directly="<<x.checks<<" minima_base_lt4="<<x.below<<endl;};
 for(auto j:jobs){
   int tier=*max_element(j.begin()+1,j.end());
   if(tier!=last){if(last)stats();cout<<"starting_max_tail="<<tier<<endl;last=tier;}
   x.t=j[0];x.e.s.r={j[0],j[0],1,j[1],j[2],j[3],j[4],j[5]};
   x.e.s.g={1,1,0,0,0,0,0,0};x.setup();int size=0;for(int a:x.e.s.r)size+=a;
   x.partitions(0,size,size);++x.shapes;
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
 }
 stats();
}
'''
(w/"sweep.cpp").write_text(old+code)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3",str(w/"sweep.cpp"),"-o",str(w/"sweep")],check=True)
# After the planted prefix the ballot totals are (2t+1,2t+1), and the
# preceding row consists entirely of twos. Replacing the first three rows
# by the two straight rows (2t+1,2t+1), with gap 2g3 to row four, leaves
# exactly the same completions. Hence ordinary rank-7 Horn is exact.
# Feasibility and the base count are both monotone in every gap. Checking
# all coordinatewise minimal plantable profiles at g1=1 suffices if all
# of them already have at least four base tableaux.
subprocess.run([str(w/"sweep"),str(w/"horn7.txt"),"4","242"],check=True,timeout=265)
```
