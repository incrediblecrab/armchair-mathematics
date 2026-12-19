```python
# Enumerate the multiplicity-13 branch up to GL(2,7). A hole t in the
# subset sums of Q is equivalent to Q*(-t) being zero-sum-free.
import base64, collections, pathlib, shutil, subprocess, tempfile, zlib

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <set>
#include <string>
using namespace std;
using U=uint64_t;
constexpr U ALL=(U(1)<<49)-1;
U nowrap[7],bit[49],nodes=0,leaves=0;
int minusj[49][7],inv[]={0,1,4,5,2,3,6};
set<string> maximal,qs;
int md(int a){return (a%7+7)%7;}
int det(int a,int b){return md((a%7)*(b/7)-(a/7)*(b%7));}
U sh(U v,int g){
    int x=g%7,y=7*(g/7);
    U w=((v&nowrap[x])<<x)|((v&~nowrap[x])>>(7-x));
    return ((w<<y)&ALL)|(w>>(49-y));
}
string canon(const string &s){
    int h[49]={};for(unsigned char g:s) ++h[g];
    int mx=*max_element(h,h+49);
    string best(s.size(),100);
    for(int a=1;a<49;a++) if(h[a]==mx){
        int my=0;for(int b=1;b<49;b++) if(det(a,b)) my=max(my,h[b]);
        if(!my) continue;
        for(int b=1;b<49;b++) if(h[b]==my && det(a,b)){
            int iv=inv[det(a,b)];string v;
            for(unsigned char g:s)
                v+=char(det(g,b)*iv%7+7*(det(a,g)*iv%7));
            sort(v.begin(),v.end());best=min(best,v);
        }
    }
    if(best[0]==100) abort();
    return best;
}
void dfs(string &s,U sums,U used,int prev,int last,bool flat){
    ++nodes;int n=s.size();
    if(n==12){++leaves;maximal.insert(canon(s));return;}
    // Every subsequent term strictly increases the subset-sum set:
    // otherwise it stabilizes that set and its negative is already present.
    if(__builtin_popcountll(sums)+12-n>49) return;
    for(int m=min(last,12-n);m>=1;m--){
        int lo=n?(m==last?prev+1:1):1, hi=!n?1:flat?7:48;
        for(int g=lo;g<=hi;g++){
            if(used&bit[g]) continue;
            bool ok=true;
            for(int j=1;j<=m;j++) if(sums&bit[minusj[g][j]]){ok=false;break;}
            if(!ok) continue;
            U e=sums;for(int j=0;j<m;j++) e|=sh(e,g);
            s.append(m,char(g));dfs(s,e,used|bit[g],g,m,flat&&g<7);
            s.resize(n);
        }
    }
}
int main(){
    for(int g=0;g<49;g++){
        bit[g]=U(1)<<g;
        for(int x=0;x<7;x++) if(g%7+x<7) nowrap[x]|=bit[g];
        for(int j=1;j<=6;j++) minusj[g][j]=md(-j*(g%7))+7*md(-j*(g/7));
    }
    string s;dfs(s,1,0,0,6,true);
    for(auto &a:maximal) for(int i=0;i<12;i++){
        if(i && a[i]==a[i-1]) continue;
        auto q=a;q.erase(i,1);qs.insert(canon(q));
    }
    fprintf(stderr,"nodes=%llu anchored leaves=%llu GL classes length12=%zu deleted length11=%zu\n",
       (unsigned long long)nodes,(unsigned long long)leaves,maximal.size(),qs.size());
    for(auto &q:qs) fwrite(q.data(),1,11,stdout);
}
'''
with tempfile.TemporaryDirectory() as td:
    w=pathlib.Path(td)
    (w/"q.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(w/"q.cpp"),"-o",str(w/"q")],check=True)
    p=subprocess.run([str(w/"q")],capture_output=True,timeout=240,check=True)
raw=p.stdout
assert len(raw)%11==0
print(p.stderr.decode().strip())
def add(a,b):
    return (a%7+b%7)%7+7*((a//7+b//7)%7)
hist=collections.Counter()
shapes=collections.Counter()
for i in range(0,len(raw),11):
    q=raw[i:i+11]
    d={0}
    for g in q:
        assert not any(add(v,g)==0 for v in d)
        d |= {add(v,g) for v in d}
    h=set(range(49))-d
    assert h
    hist[len(h)]+=1
    shapes[max(collections.Counter(q).values()),len(h)]+=1
print("Q by hole count:",sorted(hist.items()))
print("Q by (maximum multiplicity, hole count):",sorted(shapes.items()))
print("singleton assignments before endpoint tests:",sum(c*h**7 for h,c in hist.items()))
print("Q catalogue (sorted 11-byte records, zlib/base85):",base64.b85encode(zlib.compress(raw,9)).decode())
```
