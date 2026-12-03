```python
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess, shutil

# Look for a single seam coloring that extends to EVERY locally eligible disk
# with the specified signature, now without a Hamming-distance restriction.
E=([(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+1)%5) for i in range(5)]
   +[(i,5+i) for i in range(5)]+[((i+1)%5,5+i) for i in range(5)]
   +[(5+i,10) for i in range(5)])
nb=[[] for _ in range(11)]
for j,(u,v) in enumerate(E):
    nb[u].append((v,j)); nb[v].append((u,j))
cy={3:[],4:[],5:[]}
for s in range(11):
    def dfs(p,m):
        for v,j in nb[p[-1]]:
            if v==s and len(p)>=3 and p[1]<p[-1]:
                cy[len(p)].append(m|1<<j)
            elif len(p)<5 and v>s and v not in p:
                dfs(p+[v],m|1<<j)
    dfs([s],0)
C=[(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
pal=[[C.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in C]
     for p in permutations(range(5))]
allstates=[]
def gen(s,stab):
    if len(s)==5:
        allstates.append(s); return
    for j in range(10):
        if all(p[j]>=j for p in stab):
            gen(s+[j],[p for p in stab if p[j]==j])
gen([],pal)
def orbit(s):
    return {t[i:]+t[:i] for t in (s,s[::-1]) for i in range(5)}
sigs=sorted({min(orbit(s)) for s in product((2,4,6),repeat=5)},
            key=lambda s:(-s.count(6),s))
def init(x): return '{'+','.join(str(y) for y in x)+'}'
def matrix(rows): return '{'+','.join(init(row) for row in rows)+'}'
head=('#include <cstdio>\n#include <cstdlib>\n#include <algorithm>\n#include <vector>\n'
      '#include <array>\n#include <random>\n#include <chrono>\nusing namespace std;\n'
      +''.join(f'const int c{k}[]={init(v)};\n' for k,v in cy.items())
      +f'const int cols[]={init(C)}, states[][5]={matrix(allstates)}, '
      +f'sigs[][5]={matrix(sigs)}, mult[]={init([len(orbit(s)) for s in sigs])};\n')
cpp=r'''
const int ALL=(1<<25)-1;
int N[4][10],U[4][1024],adj[25],witness2;
long long calls;
struct Box {int a,b,m;};
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
void conflicts(int m){
    fill(adj,adj+25,0);
    for(int c:c3){
        int r=c&~m;
        if(pc(r)==2){int x=r&-r,y=r^x;adj[ix(x)]|=y;adj[ix(y)]|=x;}
    }
}
int pivot(int h){
    int best=-1,j=-1;
    for(int z=h;z;z&=z-1){
        int i=ix(z),deg=pc(adj[i]&h);
        if(deg>best){best=deg;j=i;}
    }
    return j;
}
long long counttypes(int h){
    if(!h)return 1;
    int j=pivot(h),n=adj[j]&h;
    if(!n)return 1LL<<pc(h);
    h^=1<<j;
    return counttypes(h)+counttypes(h&~n);
}
bool extends(int a,int b,int m,int s){
    ++calls;
    const int *S=states[s];
    int h[5],ring[5],pole[5];
    auto typ=[&](int j){int bit=1<<j;return (a&bit)?0:(b&bit)?1:(m&bit)?2:3;};
    for(int i=0;i<5;i++){
        h[i]=N[typ(10+i)][S[i]]&N[typ(15+i)][S[(i+1)%5]];
        if(!h[i])return false;
        ring[i]=typ(5+i);pole[i]=typ(20+i);
    }
    for(int p=0;p<10;p++){
        int d[5],j=0;bool live=true;
        for(int i=0;i<5;i++){
            d[i]=h[i]&N[pole[i]][p];
            if(!d[i]){live=false;break;}
            if(pc(d[i])<pc(d[j]))j=i;
        }
        if(!live)continue;
        for(int f=d[j];f;f&=f-1){
            int z=f&-f,q=z;
            for(int k=1;k<5 && q;k++){
                int i=(j+k)%5;
                q=U[ring[(i+4)%5]][q]&d[i];
            }
            if(q&N[ring[(j+4)%5]][ix(z)])return true;
        }
    }
    return false;
}
bool every(int a,int b,int m,int s){
    // On optional edges, overlap exactly 1 certifies both actual types.
    if(extends(a,b,m,s))return true;
    int opt=ALL&~(a|b|m);
    if(!opt || !extends(a,b|opt,m,s)){witness2=a;return false;}
    int j=pivot(opt);
    return every(a|(1<<j),b|adj[j],m,s) && every(a,b|(1<<j),m,s);
}
int score(int s){
    int rep=0,diag=0,used=0;
    for(int i=0;i<5;i++){
        used|=cols[states[s][i]];
        rep+=states[s][i]==states[s][(i+1)%5];
        diag+=states[s][i]==states[s][(i+2)%5];
    }
    return 40*diag+4*rep-pc(used);
}
int main(){
    for(int i=0;i<10;i++)for(int j=0;j<10;j++){
        int q=pc(cols[i]&cols[j]),bit=1<<j;
        if(q>=1)N[0][i]|=bit;
        if(q<=1)N[1][i]|=bit;
        if(!q)N[2][i]|=bit;
        if(q==1)N[3][i]|=bit;
    }
    for(int t=0;t<4;t++)for(int z=1;z<1024;z++)
        U[t][z]=U[t][z&(z-1)]|N[t][ix(z)];
    long long all=0,cert=0; int done=0;
    auto start=chrono::steady_clock::now();
    for(unsigned si=0;si<sizeof(sigs)/sizeof(sigs[0]);si++){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
        const int*sig=sigs[si];
        int A=0,B=0,M=0;
        for(int j=0;j<5;j++)(sig[j]==2?A:sig[j]==4?B:M)|=1<<j;
        vector<Box> boxes;
        long long ct=0;
        if(M!=31)for(int mask=0;mask<1<<20;mask++){
            int m=(mask<<5)|M,a=A,b=B; bool ok=true;
            for(int c:c3){
                int r=c&~m;
                if(!r){ok=false;break;}
                if(!(r&(r-1)))a|=r;
            }
            if(!ok || (a&b))continue;
            for(int c:c5)if(!(c&~m)){ok=false;break;}
            if(!ok)continue;
            for(int c:c4){
                int r=c&~m;
                if(r && !(r&(r-1)))b|=r;
            }
            if(a&b)continue;
            conflicts(m);
            for(int z=a;z;z&=z-1)b|=adj[ix(z)];
            if(a&b)continue;
            boxes.push_back({a,b,m});ct+=counttypes(ALL&~(a|b|m));
        }
        vector<int> candidates;
        for(unsigned s=0;s<sizeof(states)/sizeof(states[0]);s++){
            bool ok=true;
            for(int i=0;i<5;i++)
                if(!(N[sig[i]/2-1][states[s][i]]&(1<<states[s][(i+1)%5])))ok=false;
            if(ok)candidates.push_back(s);
        }
        stable_sort(candidates.begin(),candidates.end(),[](int s,int t){return score(s)<score(t);});
        mt19937 rng(4711+si);shuffle(boxes.begin(),boxes.end(),rng);
        int trials=0,win=-1; calls=0;
        while(!boxes.empty() && !candidates.empty()){
            int s=candidates.front();bool ok=true;++trials;
            for(auto [a,b,m]:boxes){
                conflicts(m);
                if(every(a,b,m,s))continue;
                int aa=witness2,bb=ALL&~(m|aa);
                if(extends(aa,bb,m,s))abort();
                // This concrete eligible completion rules out every orbit that
                // fails here, but is NOT itself claimed to be a counterexample.
                candidates.erase(remove_if(candidates.begin(),candidates.end(),
                    [&](int t){return !extends(aa,bb,m,t);}),candidates.end());
                ok=false;break;
            }
            if(ok){win=s;break;}
        }
        for(int i=0;i<5;i++)printf("%d",sig[i]);
        printf(" orientations=%d unitMasks=%zu eligibleDisks=%lld trials=%d probes=%lld ",
               mult[si],boxes.size(),ct,trials,calls);
        if(!ct)printf("EMPTY");
        else if(win<0)printf("NO_UNIVERSAL_ORBIT");
        else{
            printf("UNIVERSAL");
            for(int i=0;i<5;i++)printf(" %d",cols[states[win][i]]);
            cert+=mult[si]*ct;
        }
        printf("\n");fflush(stdout);
        all+=mult[si]*ct;++done;
    }
    printf("signatures finished %d/%zu; oriented locally eligible disks %lld; covered by universal orbit %lld\n",
           done,sizeof(sigs)/sizeof(sigs[0]),all,cert);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"test.cpp").write_text(head+cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17",str(p/"test.cpp"),"-o",str(p/"test")],check=True)
    subprocess.run([str(p/"test")],check=True,timeout=280)
```
