```python
import shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
struct State { U a[13]{}, b[13]{}, c[13]{}, d[13]{}; };
State edge[1024],base;
vector<State> block;
vector<vector<int>> orb;
vector<int> fixeds, large, pick, witness;
int permu[11], W, n, ord, cycles;
long long visits, leaves, seeds;
bool stopped;
chrono::steady_clock::time_point deadline;

int norm(int v){return ((v&1)?(v^2047):v)>>1;}
int perm(int v){
    int u=0;
    for(int j=0;j<11;j++) if(v&(1<<j))u|=1<<permu[j];
    return u;
}
void merge(State &s,const State &t){
    for(int i=0;i<W;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]); s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]); s.c[i]|=t.c[i];
    }
}
bool valid(const State &s){
    for(int i=0;i<W;i++)if(s.b[i]&s.d[i])return false;
    return true;
}
bool extend(State &s,int k){
    merge(s,block[k*n+k]);
    for(int j:pick)merge(s,block[k*n+j]);
    return valid(s);
}
bool halt(){
    if((++visits&65535)==0 && chrono::steady_clock::now()>=deadline)stopped=true;
    return stopped || !witness.empty();
}
void addlarge(const State &s, int start, int left){
    if(halt())return;
    if(!left){
        leaves++;
        for(int i:pick)for(int x:orb[i])witness.push_back(x<<1);
        return;
    }
    for(int h=start;h<=(int)large.size()-left;h++){
        if((h&63)==0 && halt())return;
        int k=large[h];
        State t=s;
        if(!extend(t,k))continue;
        pick.push_back(k);addlarge(t,h+1,left-1);pick.pop_back();
        if(stopped||!witness.empty())return;
    }
}
// Canonicalize a set of fixed words under translations by its members
// and permutations of the equal-length cycles and of the singleton columns.
vector<vector<int>> fixedMaps;
bool canonical(){
    vector<int> v;
    for(int i:pick)v.push_back(orb[i][0]);
    sort(v.begin(),v.end());
    for(const auto &mp:fixedMaps)for(int a:v){
        vector<int> u;
        for(int x:v)u.push_back(mp[x^a]);
        sort(u.begin(),u.end());
        if(u<v)return false;
    }
    return true;
}
void addfixed(const State &s,int start,int left,int nl){
    if(halt())return;
    if(!left){
        if(!canonical())return;
        seeds++;
        addlarge(s,0,nl);return;
    }
    for(int i=start;i<=(int)fixeds.size()-left;i++){
        int k=fixeds[i];
        State t=s;
        if(!extend(t,k))continue;
        pick.push_back(k);addfixed(t,i+1,left-1,nl);pick.pop_back();
        if(stopped||!witness.empty())return;
    }
}
void search(int p,int c,int f,int seconds){
    ord=p;cycles=c;
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    for(int j=0;j<11;j++)permu[j]=(j<p*c)?j-j%p+(j%p+1)%p:j;
    orb.clear(); fixeds.clear();large.clear();pick.clear();
    bool seen[1024]{};
    for(int x=0;x<1024;x++)if(!seen[x]){
        int y=x,k=orb.size();vector<int> z;
        do{seen[y]=true;z.push_back(y);y=norm(perm(y<<1));}while(y!=x);
        (z.size()==1?fixeds:large).push_back(k);orb.push_back(z);
    }
    n=orb.size();
    vector<int> masks;
    for(int s=0;s<2048;s++){
        int pop=__builtin_popcount((unsigned)s);
        if(pop!=4 && pop!=5)continue;
        int v=s;
        for(int j=1;j<p;j++)v=min(v, s); // representative determined below
        bool repr=true;v=perm(s);
        while(v!=s){if(v<s){repr=false;break;}v=perm(v);}
        if(repr)masks.push_back(s);
    }
    W=(masks.size()+63)/64; base=State();
    for(int x=0;x<1024;x++){
        edge[x]=State();
        for(int j=0;j<(int)masks.size();j++){
            int s=masks[j],t=s^2047,v=x<<1;U bit=U(1)<<(j%64);
            if((v&s)==0 || (v&s)==s)edge[x].a[j/64]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[j/64]|=bit;
            if(__builtin_popcount((unsigned)s)==4)base.b[j/64]|=bit;
        }
    }
    block.assign(n*n,State());
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        State &z=block[i*n+j];
        for(int x:orb[i])for(int y:orb[j])
            if(i!=j || x<y)merge(z,edge[x^y]);
        block[j*n+i]=z;
    }
    fixedMaps.clear();
    vector<int> cp(c),sp(11-p*c);
    for(int i=0;i<c;i++)cp[i]=i;
    for(int i=0;i<(int)sp.size();i++)sp[i]=i;
    do{
        do{
            vector<int> mp(1024);
            for(int k:fixeds){
                int v=orb[k][0]<<1,u=0;
                for(int j=0;j<11;j++)if(v&(1<<j)){
                    int h=(j<p*c)?p*cp[j/p]+j%p:p*c+sp[j-p*c];
                    u|=1<<h;
                }
                mp[v>>1]=norm(u);
            }
            fixedMaps.push_back(mp);
        }while(next_permutation(sp.begin(),sp.end()));
    }while(next_permutation(cp.begin(),cp.end()));
    visits=leaves=seeds=0;stopped=false;
    // The full set has f>0 fixed words, so translate one of them to zero.
    pick.push_back(fixeds[0]);
    addfixed(base,1,f-1,(13-f)/p);
    printf("p=%d cycles=%d fixed=%d projection_orbits=%zu canonical_seeds=%lld visits=%lld %s\n",
           p,c,f,masks.size(),seeds,visits,!witness.empty()?"WITNESS":stopped?"cutoff":"exhausted");
    fflush(stdout);
}
int main(){
    int jobs[][4]={{5,2,3,12},{7,1,6,14},{3,3,1,65},{3,3,4,45},
                   {3,2,1,50},{3,2,4,48}};
    for(auto &j:jobs){search(j[0],j[1],j[2],j[3]);if(!witness.empty())break;}
    if(!witness.empty()){
        printf("ROWS");for(int x:witness)printf(" %d",x);printf("\n");
    }
}
'''
cc = next((shutil.which(x) for x in ("g++", "clang++", "c++") if shutil.which(x)), None)
if cc:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"orbit.cpp").write_text(src)
        subprocess.run([cc, "-O3", "-std=c++17", str(p/"orbit.cpp"), "-o", str(p/"orbit")],
                       check=True)
        out = subprocess.check_output([str(p/"orbit")], text=True, timeout=260)
    print(out, end="")
    for line in out.splitlines():
        if line.startswith("ROWS "):
            rows = list(map(int, line.split()[1:]))
            assert len(rows) == len(set(rows)) == 13
            hist = Counter()
            for s in range(0, 2048, 2):
                counts = []
                for t in (s, 2047 ^ s):
                    bins = Counter(min(x&t, (~x)&t) for x in rows)
                    counts.append(sum(v*(v-1)//2 for v in bins.values()))
                hist[min(counts)] += 1
            print("Independent minimum-side collision histogram:", sorted(hist.items()))
            assert max(hist) <= 1
else:
    print("Orbit search not run: no compiler.")
```
