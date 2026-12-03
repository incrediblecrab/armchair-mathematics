```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
struct B { U a[10]{}, b[10]{}, c[10]{}, d[10]{}; };
struct O { int x,y; bool single()const{return x==y;} };
int W,n,c,f;
B base,edge[1024];
vector<O> orb;
vector<B> block;
vector<int> fixeds,large,pick,ans,cls;
long long visits,firsts;
bool stopped;
chrono::steady_clock::time_point deadline;

int norm(int v){return ((v&1)?(v^2047):v)>>1;}
int perm(int v){
    int u=v;
    for(int j=0;j<c;j++){int t=((v>>(2*j))^(v>>(2*j+1)))&1;u^=(3*t)<<(2*j);}
    return u;
}
void merge(B &s,const B &t){
    for(int i=0;i<W;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]); s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]); s.c[i]|=t.c[i];
    }
}
bool valid(const B &s){
    for(int i=0;i<W;i++)if(s.b[i]&s.d[i])return false;
    return true;
}
bool extend(B &s,int k){
    merge(s,block[k*n+k]);
    for(int j:pick)merge(s,block[k*n+j]);
    return valid(s);
}
void setup(int cc){
    c=cc;orb.clear();fixeds.clear();large.clear();
    for(int x=0;x<1024;x++){
        int y=norm(perm(x<<1));
        if(y<x)continue;
        (x==y?fixeds:large).push_back(orb.size());orb.push_back({x,y});
    }
    n=orb.size();
    vector<int> masks;
    for(int s=0;s<2048;s++){
        int h=__builtin_popcount((unsigned)s);
        if((h==4||h==5)&&s<=perm(s))masks.push_back(s);
    }
    W=(masks.size()+63)/64;
    if(W>10)__builtin_abort();
    base=B{};
    for(int x=0;x<1024;x++){
        B &e=edge[x];e=B{};
        for(int j=0;j<(int)masks.size();j++){
            int s=masks[j],t=s^2047,v=x<<1;U bit=U(1)<<(j%64);
            if((v&s)==0 || (v&s)==s)e.a[j/64]|=bit;
            if((v&t)==0 || (v&t)==t)e.c[j/64]|=bit;
            if(__builtin_popcount((unsigned)s)==4)base.b[j/64]|=bit;
        }
    }
    block.assign(n*n,B{});
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        B &z=block[i*n+j];O a=orb[i],b=orb[j];
        if(i==j){if(!a.single())merge(z,edge[a.x^a.y]);}
        else {
            merge(z,edge[a.x^b.x]);
            if(!a.single())merge(z,edge[a.y^b.x]);
            if(!b.single())merge(z,edge[a.x^b.y]);
            if(!a.single()&&!b.single())merge(z,edge[a.y^b.y]);
        }
        block[j*n+i]=z;
    }
    // A word's orbit under the column centralizer is determined by the
    // unordered contents of the c pairs and the number of marked singletons,
    // up to complementing the entire word.
    cls.resize(n);
    for(int k=0;k<n;k++){
        auto key=[&](int v){
            int mixed=0,ones=0;
            for(int j=0;j<c;j++){int t=(v>>(2*j))&3;mixed+=t==1||t==2;ones+=t==3;}
            return ((mixed*12+ones)*12+__builtin_popcount((unsigned)(v>>(2*c))));
        };
        int v=orb[k].x<<1;
        cls[k]=min(key(v),key(2047^v));
    }
}
int mode;
void walk(const B &s,int fi,int li,int nf,int nl){
    if(stopped||!ans.empty())return;
    if(((++visits)&4095)==0 && chrono::steady_clock::now()>=deadline){stopped=true;return;}
    if(!nf&&!nl){
        for(int k:pick){ans.push_back(orb[k].x<<1);if(!orb[k].single())ans.push_back(orb[k].y<<1);}
        return;
    }
    bool takefixed=nf && (!nl || (mode==0?nf>=nl:mode==1?nf>1:pick.size()%3==0));
    const auto &v=takefixed?fixeds:large;
    int start=takefixed?fi:li,need=takefixed?nf:nl;
    for(int i=start;i<=(int)v.size()-need;i++){
        if(stopped||!ans.empty())return;
        int k=v[i];
        if(!takefixed){
            // Two double orbits may not have the same internal XOR:
            // splitting the columns by that XOR gives two pairs on both sides.
            int d=orb[k].x^orb[k].y;bool dup=false;
            for(int j:pick)if((orb[j].x^orb[j].y)==d){dup=true;break;}
            if(dup)continue;
        }
        B t=s;if(!extend(t,k))continue;
        pick.push_back(k);
        walk(t,takefixed?i+1:fi,takefixed?li:i+1,nf-takefixed,nl-!takefixed);
        pick.pop_back();
    }
}
void search(int ff,int seconds){
    f=ff;int m=(13-f)/2;
    if(m>((1<<c)-1))return;
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    visits=firsts=0;stopped=false;mode=0;
    pick={fixeds[0]}; // Translate an invariant row to zero (13 is odd).
    vector<int> reps;
    for(int i=0;i<(int)large.size();i++){
        if(stopped||!ans.empty())break;
        int k=large[i];
        if(find(reps.begin(),reps.end(),cls[k])!=reps.end())continue;
        reps.push_back(cls[k]);
        // In the lexicographically least list of double orbits obtainable
        // by centralizing permutations, the first is its class representative.
        B t=base;if(!extend(t,k))continue;
        firsts++;pick.push_back(k);walk(t,1,i+1,f-1,m-1);pick.pop_back();
    }
    printf("swaps=%d fixed=%d firsts=%lld visits=%lld %s\n",c,f,firsts,visits,
           ans.empty()?(stopped?"cutoff":"exhausted"):"WITNESS");fflush(stdout);
}
int main(){
    struct Job{int c,f,s;};
    Job jobs[]={{5,1,55},{5,3,35},{5,5,18},{5,7,5},{5,9,3},
                {4,1,30},{4,3,23},{4,5,20},{4,7,5},{4,9,3},
                {3,1,12},{3,3,10},{3,5,8},{3,7,5},{3,9,3}};
    int prev=0;
    for(auto j:jobs){
        if(!ans.empty())break;
        if(prev!=j.c){setup(j.c);prev=j.c;}
        search(j.f,j.s);
    }
    if(!ans.empty()){printf("ROWS");for(int x:ans)printf(" %d",x);printf("\n");}
}
'''
cc = next((shutil.which(x) for x in ("g++","clang++","c++") if shutil.which(x)),None)
if cc:
    with TemporaryDirectory() as td:
        p = Path(td)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc,"-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        out=subprocess.check_output([str(p/"s")],text=True,timeout=265)
    print(out,end="")
    for line in out.splitlines():
        if line.startswith("ROWS "):
            rows=list(map(int,line.split()[1:]))
            hist=Counter()
            for s in range(0,2048,2):
                counts=[]
                for u in (s,2047^s):
                    b=Counter(min(x&u,(~x)&u) for x in rows)
                    counts.append(sum(k*(k-1)//2 for k in b.values()))
                hist[min(counts)]+=1
            assert len(rows)==len(set(rows))==13 and max(hist)<=1
            print("Independent minimum-side collision histogram:",sorted(hist.items()))
else:
    print("Involution search not run: no compiler.")
```
