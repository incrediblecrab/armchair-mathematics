```python
from pathlib import Path
import hashlib, shutil, subprocess, tempfile, time

w = Path(tempfile.mkdtemp(prefix="dd41-certified-"))
start = time.monotonic()
print("Generating and independently checking the proof in the same run:", w, flush=True)

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
struct Node { I l,r; };
static_assert(sizeof(Node)==8);
int n,p,k;
U mask(int h){return (U(1)<<h)-1;}
U gray(U r){return r^(r>>1);}
void need(bool x,const char* msg){if(!x){fprintf(stderr,"FAILED: %s\n",msg);exit(2);}}

// Generator: group ranks by their first p bits. A substring matcher rejects
// a smaller rotated prefix; a tied rotated prefix requires a full comparison.
namespace gen {
struct Pool {
    vector<Node> v{{0,0},{0,0}};
    unordered_map<U,I> tab;
    I put(I l,I r){
        if(!l && !r)return 0;
        U key=(U(l)<<32)|r;
        auto it=tab.find(key);
        if(it!=tab.end())return it->second;
        I a=v.size();v.push_back({l,r});tab.emplace(key,a);return a;
    }
    void reset(){v.resize(2);tab.clear();}
} G,L;
struct Step{int q;bool hit;};
struct D{I all,tie;};
Step tr[44][2];
D dp[44][44][2];
int bit[44],rb[44],fail[44];
vector<I> memo;
U tied=0,rejected=0;
bool first(U t){
    U x=gray(t);
    for(int s=1;s<n;s++){
        x=((x<<1)&mask(n))|(x>>(n-1));
        U y=x;for(int j=1;j<n;j*=2)y^=y>>j;
        if(y<t)return false;
    }
    return true;
}
bool init(U P){
    for(int i=0;i<p;i++){
        bit[i]=(gray(P)>>(p-1-i))&1;
        rb[i]=(P>>(p-1-i))&1;
    }
    fail[0]=fail[1]=0;
    for(int i=1;i<p;i++){
        int j=fail[i];
        while(j && bit[j]!=bit[i])j=fail[j];
        fail[i+1]=j+(bit[j]==bit[i]);
    }
    for(int q=0;q<p;q++)for(int x=0;x<2;x++){
        int best=0;bool bad=false;
        for(int j=q;;j=fail[j]){
            if(x==bit[j])best=max(best,j+1);
            else if(rb[j]){bad=true;break;}
            if(!j)break;
        }
        tr[q][x]={bad?-1:(best==p?fail[p]:best),best==p};
    }
    int q=0;
    for(int i=0;i<p;i++){q=tr[q][bit[i]].q;if(q<0)return false;}
    need(q==fail[p],"matcher prefix state");
    return true;
}
I copy_to_global(I a){
    if(memo[a]!=UINT32_MAX)return memo[a];
    Node z=L.v[a];
    I l=copy_to_global(z.l);
    I r=copy_to_global(z.r);
    return memo[a]=G.put(l,r);
}
I correct(I all,I tie,int h,U t){
    if(!tie)return copy_to_global(all);
    if(!h){
        tied++;
        if(!first(t)){rejected++;return 0;}
        return 1;
    }
    Node a=L.v[all],b=L.v[tie];
    I l=correct(a.l,b.l,h-1,2*t);
    I r=correct(a.r,b.r,h-1,2*t+1);
    return G.put(l,r);
}
I prefix(U P){
    if(!init(P))return 0;
    L.reset();
    for(int q=0;q<p;q++){
        int st=q;bool hit=false;
        for(int i=0;i<p-1 && st>=0;i++){
            Step z=tr[st][bit[i]];st=z.q;hit|=z.hit;
        }
        dp[0][q][0]=dp[0][q][1]={I(st>=0),I(st>=0 && hit)};
    }
    for(int h=1;h<=k;h++)for(int q=0;q<p;q++)for(int d=0;d<2;d++){
        D ch[2]{};
        for(int u=0;u<2;u++){
            Step z=tr[q][d^u];
            if(z.q>=0){
                ch[u]=dp[h-1][z.q][u];
                if(z.hit)ch[u].tie=ch[u].all;
            }
        }
        I all=L.put(ch[0].all,ch[1].all);
        I tie=L.put(ch[0].tie,ch[1].tie);
        dp[h][q][d]={all,tie};
    }
    memo.assign(L.v.size(),UINT32_MAX);memo[0]=0;memo[1]=1;
    D z=dp[k][fail[p]][P&1];
    return correct(z.all,z.tie,k,P);
}
void run(const char* path){
    vector<I> roots(U(1)<<p);
    for(U P=0;P<roots.size()/2;P++)roots[P]=prefix(P);
    for(size_t m=roots.size();m>1;m/=2)
        for(size_t j=0;j<m/2;j++)roots[j]=G.put(roots[2*j],roots[2*j+1]);
    I hdr[4]={I(n),I(p),I(G.v.size()),roots[0]};
    FILE* f=fopen(path,"wb");need(f,"create proof DAG");
    need(fwrite(hdr,4,4,f)==4,"write header");
    need(fwrite(G.v.data(),8,G.v.size(),f)==G.v.size(),"write nodes");
    need(!fclose(f),"close proof DAG");
    printf("Generated n=%d nodes=%u tied-candidates=%llu rejected-after-tie=%llu\n",
           n,hdr[2],(unsigned long long)tied,(unsigned long long)rejected);
}
}

// Independent verifier: neither runs the generator nor relies on its matcher.
// It reads only the serialized rank language. For every rotation, it compares
// rank substrings directly, expanding to leaves only when p prefix bits tie.
namespace verify {
vector<Node> v;
vector<int> H;
vector<U> lo,hi,mn;
U checks=0,ties=0;
U inverse_gray(U x){U t=0;while(x){t^=x;x>>=1;}return t;}
I child(I a,int b){return b?v[a].r:v[a].l;}
void leaves(I id,U t,int s){
    if(!id)return;
    if(id==1){
        U x=gray(t),y=((x<<s)&mask(n))|(x>>(n-s));
        need(inverse_gray(y)>=t,"accepted nonminimal rank");
        ++ties;return;
    }
    leaves(v[id].l,2*t,s);leaves(v[id].r,2*t+1,s);
}
void prescribed(I id,U t,int len,U bits,int s){
    for(int j=len-1;j>=0 && id;--j){
        int b=(bits>>j)&1;id=child(id,b);t=2*t+b;
    }
    leaves(id,t,s);
}
void piece(I id,U t,int len,int d,U target,int s){
    if(!id)return;
    int m=H[id];need(m>=len,"piece height");
    U least=(d?(mask(m)^hi[id]):lo[id])>>(m-len);
    ++checks;need(least>=target,"nonwrapping rotation below reference");
    if(least==target)prescribed(id,t,len,target^(d?mask(len):0),s);
}
void tostart(I id,U t,int skip,U P,int s){
    if(!id)return;
    if(!skip){piece(id,t,p,t&1,P,s);return;}
    tostart(v[id].l,2*t,skip-1,P,s);
    tostart(v[id].r,2*t+1,skip-1,P,s);
}
void wrap_ties(I id,U t,int h,U target){
    if(!id || mn[id]!=target)return;
    if(H[id]==h+1){
        for(int d=0;d<2;d++)
            prescribed(child(id,d),2*t+d,h,target^(d?mask(h):0),n-h);
    }else{
        wrap_ties(v[id].l,2*t,h,target);
        wrap_ties(v[id].r,2*t+1,h,target);
    }
}
void run(const char* path){
    FILE* f=fopen(path,"rb");need(f,"open proof");I hdr[4];
    need(fread(hdr,4,4,f)==4,"read header");
    n=hdr[0];p=hdr[1];k=n-p;I N=hdr[2],root=hdr[3];
    need(n>0 && n<63 && p>0 && p<25 && p<=k && N>=3 && root<N,"dimensions");
    v.resize(N);need(fread(v.data(),8,N,f)==N && fgetc(f)==EOF,"read nodes");fclose(f);
    need(!(v[0].l|v[0].r|v[1].l|v[1].r),"terminal nodes");
    H.assign(N,-1);lo.resize(N);hi.resize(N);H[1]=0;
    for(I i=2;i<N;i++){
        I l=v[i].l,r=v[i].r;
        need((l||r) && l<i && r<i,"topological order");
        need(!l || !r || H[l]==H[r],"level mismatch");
        int h=H[l?l:r];need(h>=0 && h<n,"invalid height");H[i]=h+1;
        lo[i]=l?lo[l]:(U(1)<<h)+lo[r];
        hi[i]=r?(U(1)<<h)+hi[r]:hi[l];
    }
    need(H[root]==n && lo[root]==0 && hi[root]<(U(1)<<(n-1)),"root language");

    vector<U> ways(N),example(N);
    ways[root]=1;
    U boundaries=0,bad=0,gaps=0,maxstep=0,A=0,B=0;
    for(I i=N;i-->2;){
        need(ways[i]>0,"unreachable proof node");
        I l=v[i].l,r=v[i].r;
        if(l && r){
            U a=hi[l],b=(U(1)<<(H[i]-1))+lo[r],d=a^b;
            boundaries+=ways[i];
            if(d&(d+1))bad+=ways[i]; // Gray(a)^Gray(b) is one bit iff d is a low-bit mask
            if(b>a+1)gaps+=ways[i];
            if(b-a>maxstep){
                maxstep=b-a;A=(example[i]<<H[i])+a;B=(example[i]<<H[i])+b;
            }
        }
        for(int u=0;u<2;u++){
            I j=child(i,u);if(!j)continue;
            if(!ways[j])example[j]=2*example[i]+u;
            ways[j]+=ways[i];
        }
    }
    U necklaces=0;for(int s=0;s<n;s++)necklaces+=U(1)<<gcd(s,n);
    need(necklaces%n==0,"Burnside divisibility");necklaces/=n;
    need(ways[1]+1==necklaces && boundaries+1==ways[1],"Burnside/transition counts");

    vector<I> roots(U(1)<<p);
    for(U P=0;P<roots.size();P++){
        I id=root;
        for(int j=p-1;j>=0 && id;j--)id=child(id,(P>>j)&1);
        roots[P]=id;if(!id)continue;
        // Before wrapping, rotated rank digit j is R[s] XOR R[s+j].
        for(int s=1;s<=p;s++){
            int fixed=p-s,d=(P>>fixed)&1;
            U val=(P&mask(fixed))^(d?mask(fixed):0),target=P>>s;
            need(val>=target,"rotation below fixed prefix");
            if(val==target)piece(id,P,s,d,P&mask(s),s);
        }
        for(int s=p+1;s<=k;s++)tostart(id,P,s-p,P,s);
    }
    U nonwrapties=ties;
    mn.resize(N);
    for(int h=1;h<p;h++){
        fill(mn.begin(),mn.end(),~U(0));
        for(I i=2;i<N;i++){
            if(H[i]<h+1 || H[i]>k)continue;
            I l=v[i].l,r=v[i].r;
            if(H[i]==h+1)mn[i]=min(l?lo[l]:~U(0),r?(mask(h)^hi[r]):~U(0));
            else mn[i]=min(mn[l],mn[r]);
        }
        for(U P=0;P<roots.size();P++){
            I id=roots[P];if(!id)continue;
            U head=P>>(p-h);
            ++checks;need(mn[id]>=head,"wrapping rotation below initial segment");
            if(mn[id]!=head)continue;
            // After wrapping the added parity is R[s] XOR R[n], the last
            // digit of the matched head. The remaining p-h bits are fixed.
            U rest=(P>>h)^((head&1)?mask(p-h):0),target=P&mask(p-h);
            need(rest>=target,"wrapping rotation below final segment");
            if(rest==target)wrap_ties(id,P,h,head);
        }
    }
    int enddist=__builtin_popcountll(gray(hi[root])^mask(n));
    printf("Verified n=%d accepted-including-zero=%llu all-necklaces=%llu consecutive-boundaries=%llu displayed-failures=%llu\n",
           n,(unsigned long long)ways[1],(unsigned long long)necklaces,
           (unsigned long long)boundaries,(unsigned long long)bad);
    printf("Nonunit rank steps=%llu largest step=%llu example=[%llu,%llu] example displayed distance=%d\n",
           (unsigned long long)gaps,(unsigned long long)maxstep,(unsigned long long)A,
           (unsigned long long)B,__builtin_popcountll(gray(A)^gray(B)));
    printf("Rotation checks: subtree comparisons=%llu full-rank ties=%llu (%llu nonwrapping, %llu wrapping)\n",
           (unsigned long long)checks,(unsigned long long)ties,
           (unsigned long long)nonwrapties,(unsigned long long)(ties-nonwrapties));
    printf("Last nonconstant rank=%llu all-ones rank=%llu final displayed distance=%d\n",
           (unsigned long long)hi[root],(unsigned long long)inverse_gray(mask(n)),enddist);
    if(n==8)need(bad==2,"known composite control");
}
}
int main(int argc,char**argv){
    if(argv[1][0]=='g'){n=atoi(argv[2]);p=atoi(argv[3]);k=n-p;gen::run(argv[4]);}
    else verify::run(argv[2]);
}
'''
(w/"proof.cc").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
def run(args):
    subprocess.run(args, cwd=w, check=True, timeout=max(1, 287-(time.monotonic()-start)))
run([cc, "-O3", "-std=c++17", "proof.cc", "-o", "proof"])
for n,p in ((8,4),(41,19)):
    dag=w/f"rank{n}.dag"
    run(["./proof","generate",str(n),str(p),dag.name])
    with dag.open("rb") as f:
        print(dag.name, "bytes", dag.stat().st_size, "sha256", hashlib.file_digest(f,"sha256").hexdigest(), flush=True)
    run(["./proof","verify",dag.name])
```
