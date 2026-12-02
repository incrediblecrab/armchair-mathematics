```python
from pathlib import Path
import tempfile, subprocess, shutil

# Self-contained replay: build and verify in the same run. No dependency on
# files from a previous sandbox. The binary also accepts "verify N FILE".
work = Path(tempfile.mkdtemp(prefix="dd-replay-"))
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t; using I=uint32_t;
int n,H,M,K;
void need(bool x,const char* why){if(!x){cerr<<"FAILED: "<<why<<endl;exit(2);}}
U mask(int k){return (U(1)<<k)-1;}
U g(U a){return a^(a>>1);}
U inv(U x){for(int s=1;s<64;s*=2)x^=x>>s;return x;}
U rot(U x,int j,int k){return ((x<<j)&mask(k))|(x>>(k-j));}
int wt(U x){return __builtin_popcountll(x);}
U rep(U a,int k,int l){
    if(l<=k)return a>>(k-l);
    while(2*k<=l){a=(a<<k)|a;k*=2;}
    return (a<<(l-k))|(a>>(2*k-l));
}
struct Node{I a,b;};
struct Build{
    vector<Node> v={{0,0},{0,0}};
    unordered_map<U,I> tab;
    I join(I a,I b){
        if(!a&&!b)return 0;
        auto p=tab.emplace((U(a)<<32)|b,(I)v.size());
        if(p.second)v.push_back({a,b});
        return p.first->second;
    }
    I slice(I id,int k,U lo,U hi){
        if(!id||lo>hi||lo>mask(k))return 0;
        if(!lo&&hi>=mask(k))return id;
        need(k>0,"slice depth");U s=U(1)<<(k-1);Node c=v[id];
        I a=lo<s?slice(c.a,k-1,lo,min(hi,s-1)):0;
        I b=hi>=s?slice(c.b,k-1,lo>=s?lo-s:0,hi-s):0;
        return join(a,b);
    }
    I merge(I a,I b){
        if(!a||a==b)return b;
        if(!b)return a;
        Node x=v[a],y=v[b];I l=merge(x.a,y.a),r=merge(x.b,y.b);
        return join(l,r);
    }
    I lower(U h,U lo,U hi){
        U q[64]={},cut[64]={};vector<U> div={lo,hi+1};
        for(int l=1;l<M;l++){
            int j=n-l;q[l]=h>>(H-l);
            U B=g(q[l]),A=rep(B,l,j),w=(A<<l)|B;
            cut[l]=(inv(A)+(inv(w)<=inv((B<<j)|A)))<<l;
            if(lo<cut[l]&&cut[l]<=hi)div.push_back(cut[l]);
        }
        sort(div.begin(),div.end());div.erase(unique(div.begin(),div.end()),div.end());
        I out=0;
        for(size_t t=1;t<div.size();t++){
            I a=1,b=1;
            for(int l=1;l<M;l++){
                I z=join(a,b);U extra=div[t-1]>=cut[l],top=mask(l)-q[l];
                a=slice(z,l,q[l]+extra,mask(l));
                b=top<extra?0:slice(z,l,0,top-extra);
            }
            I p=slice(join(a,b),M,div[t-1]&mask(M),(div[t]-1)&mask(M));
            out=merge(out,p);
        }
        return out;
    }
    bool bound(int j,U r,U& lo,U& hi){
        int l=n-j;U A=g(r),B=rep(A,j,l),v=inv((A<<l)|B);
        bool strict=v>inv((B<<j)|A);
        lo=max(lo,r<<l);hi=min(hi,((r+1)<<l)-1);
        if(r&1){if(v<strict)return false;hi=min(hi,v-strict);}
        else lo=max(lo,v+strict);
        return lo<=hi;
    }
    I upper(int j,U r,U lo,U hi){
        if(!bound(j,r,lo,hi))return 0;
        if(j==H)return lower(r,lo,hi);
        I a=upper(j+1,r*2,lo,hi),b=upper(j+1,r*2+1,lo,hi);
        return join(a,b);
    }
    I shard(U pre){
        U lo=1,hi=mask(n-1);
        for(int j=1;j<K;j++)if(!bound(j,pre>>(K-j),lo,hi))return 0;
        return upper(K,pre,lo,hi);
    }
    I pack(I id,vector<I>&rem,vector<Node>&out){
        if(id<=1)return id;
        if(rem[id])return rem[id];
        Node c=v[id];I a=pack(c.a,rem,out),b=pack(c.b,rem,out);
        rem[id]=out.size();out.push_back({a,b});return rem[id];
    }
};
void put(ostream& f,I x){f.write((const char*)&x,4);}
I get(istream& f){I x;f.read((char*)&x,4);need(bool(f),"truncated DAG");return x;}
void build(string path){
    H=(n+1)/2;M=n-H;K=min(H,11);
    ofstream f(path,ios::binary);put(f,0x44444731);put(f,n);put(f,K);
    for(I pre=0;pre<(I(1)<<(K-1));pre++){
        Build d;I r=d.shard(pre);
        vector<I> rem(d.v.size());vector<Node> out(2);
        I root=d.pack(r,rem,out);put(f,out.size());put(f,root);
        for(I i=2;i<out.size();i++){put(f,out[i].a);put(f,out[i].b);}
    }
    f.close();need(bool(f),"write DAG");
}

// Verifier below does not use rep, slice, bound, lower, or the builder's inverse.
// For x=AB, F(A,B) := rk(AB)<=rk(BA) is downward closed in rk(A)
// for fixed B: compare A with prefix_|A|(B^infinity). At the first
// mismatch BA still has the periodic bit; equal prefix gives just one
// boundary value. Interchanging roles gives upward closure in rk(B)
// (the tie at the periodic boundary may be tested literally).
U rawrank(U x){U t=0;while(x){t^=x;x>>=1;}return t;}
bool nonsuffix(U a,U b){need(a<b,"rank order");U d=a^b;return (d&(d+1))!=0;}
struct V{I child[2]={};int k=0;U lo=0,hi=0,cnt=0;array<U,2> plus={};bool bad=false;};
struct Verify{
    U total=0,last=0,first=0,nodes=0,fail=0,nonex=0,graphfail=0;
    vector<U> checks; map<pair<int,int>,U> groups,dist;
    set<U> roots;U formula_miss=0;
    ofstream rows;
    Verify(string path):checks(n),rows(path+".bad.tsv"){need(bool(rows),"failure log");}
    void corner(U t,int j){
        U x=g(t),y=rot(x,j,n);
        need(t<=rawrank(y),"rotation is smaller");checks[j]++;
    }
    void edge(U a,U b){
        if(!nonsuffix(a,b))return;
        U x=g(a),y=g(b);int p=1;
        while(rot(x,p,n)!=x)p++;
        int w=wt(x>>(n-p)),h=wt(x^y),d=h;
        for(int j=1;j<n;j++){
            need(a<=rawrank(rot(x,j,n))&&b<=rawrank(rot(y,j,n)),"failure endpoint");
            d=min(d,wt(x^rot(y,j,n)));
        }
        rows<<a<<" "<<b<<" "<<p<<" "<<w<<" "<<h<<" "<<d<<"\n";
        if(fail==0||p==2)cout<<"example a b p w h d: "<<a<<" "<<b<<" "<<p<<" "<<w<<" "<<h<<" "<<d<<"\n";
        fail++;nonex+=p==n||!(w&1);graphfail+=d>1;groups[{p,w}]++;dist[{h,d}]++;
        if(n==38&&p==19){
            U q=U(1)<<19,r=a>>19;
            need(roots.insert(r).second&&a==(r+1)*(q-1)&&(r&1),"root representation");
            if(b!=(r+1)*(q+1)){
                if(formula_miss<4)cout<<"successor formula miss r a b "<<r<<" "<<a<<" "<<b<<"\n";
                formula_miss++;
            }
        }
    }
    void descend(I id,U p,const vector<V>& v){
        const V& z=v[id];if(!z.bad)return;
        I a=z.child[0],b=z.child[1];int k=z.k-1;
        descend(a,2*p,v);
        if(a&&b)edge(((2*p)<<k)+v[a].hi,((2*p+1)<<k)+v[b].lo);
        descend(b,2*p+1,v);
    }
    void read(string path){
        ifstream f(path,ios::binary);need(get(f)==0x44444731&&get(f)==I(n),"header");
        K=get(f);need(K>0&&K<n&&K<30,"K");
        for(I p=0;p<(I(1)<<(K-1));p++){
            I sz=get(f),root=get(f);need(sz>=2&&root<sz,"root ID");nodes+=sz-2;
            vector<V> v(sz);v[1].cnt=1;
            for(I i=2;i<sz;i++){
                I a=get(f),b=get(f);need((a||b)&&a<i&&b<i,"child ID");
                V &z=v[i];z.child[0]=a;z.child[1]=b;
                int k=a?v[a].k:v[b].k;
                need(k<n&&(!a||!b||v[a].k==v[b].k),"node depth");
                U s=U(1)<<k;z.k=k+1;z.cnt=v[a].cnt+v[b].cnt;
                z.lo=a?v[a].lo:s+v[b].lo;z.hi=b?s+v[b].hi:v[a].hi;
                z.bad=v[a].bad||v[b].bad||(a&&b&&nonsuffix(v[a].hi,s+v[b].lo));
            }
            if(!root){need(sz==2,"unused nodes");continue;}
            V &z=v[root];need(z.k==n-K,"shard depth");
            U head=U(p)<<z.k,low=head+z.lo,high=head+z.hi;
            need(low>=1&&high<(U(1)<<(n-1)),"constant or MSB 1");
            if(!total)first=low;edge(last,low);descend(root,p,v);last=high;total+=z.cnt;
            for(int j=1;j<K;j++){corner(low,j);corner(high,j);}
            z.plus[p&1]=U(p)+1;
            // Each reaching prefix combines with every suffix of the node.
            // Keep the largest prefix of each parity; c=1 complements the
            // suffix bits when decoded as B's standalone binary rank.
            for(I i=sz;i-->2;){
                V &u=v[i];U best=max(u.plus[0],u.plus[1]);need(best,"unreachable node");
                for(int c=0;c<2;c++)if(u.plus[c]){
                    U pre=u.plus[c]-1;need((pre&1)==U(c),"parity");
                    corner((pre<<u.k)+(c?u.hi:u.lo),n-u.k);
                }
                for(int b=0;b<2;b++)if(u.child[b]>1){
                    U q=2*(best-1)+b+1;
                    auto &s=v[u.child[b]].plus[b];s=max(s,q);
                }
            }
        }
        need(f.peek()==EOF,"trailing data");
        U end=rawrank(mask(n));edge(last,end);
        rows.close();need(bool(rows),"failure rows");
        U burn=0;for(int j=0;j<n;j++)burn+=U(1)<<gcd(j,n);
        need(burn%n==0&&total==burn/n-2,"Burnside count");
        for(int j=1;j<n;j++)need(checks[j]>0,"missing rotation");
        cout<<"n "<<n<<" nodes "<<nodes<<" sound rotation checks "<<accumulate(checks.begin(),checks.end(),U(0))
            <<" minima "<<total<<" first "<<first<<" last "<<last<<" constant "<<end
            <<" endpoint_HD "<<wt(g(first))<<" "<<wt(g(last)^mask(n))<<"\n";
        cout<<"fail "<<fail<<" rotational distance >1 among fail "<<graphfail<<" nonexempt "<<nonex<<"\n";
        for(auto item:groups)cout<<"period weight count "<<item.first.first<<" "<<item.first.second<<" "<<item.second<<"\n";
        for(auto item:dist)cout<<"HD rotational_HD count "<<item.first.first<<" "<<item.first.second<<" "<<item.second<<"\n";
        if(n==38){
            set<U> expected;U q=U(1)<<19;
            for(U r=1;r<q;r+=2){
                U x=g(r);if(x==q-1)continue;
                bool minimal=true;
                for(int j=1;j<19&&minimal;j++)minimal=r<=rawrank(rot(x,j,19));
                if(minimal)expected.insert(r);
            }
            need(expected==roots,"period-19 root set");
            cout<<"primitive odd-weight root set exact, size "<<roots.size()<<", successor formula misses "<<formula_miss<<"\n";
        }
        cout.flush();
    }
};
int main(int argc,char**argv){
    need(argc==4,"usage: build|verify N PATH");n=atoi(argv[2]);need(n>=4&&n<60,"n");
    if(string(argv[1])=="build")build(argv[3]);else need(string(argv[1])=="verify","mode");
    Verify check(argv[3]);check.read(argv[3]);
}
'''
(work / "dd.cpp").write_text(source)
subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                "dd.cpp", "-o", "dd"], cwd=work, check=True)
for n in (8, 17, 38, 43):
    subprocess.run(["./dd", "build", str(n), f"n{n}.dag"], cwd=work, check=True)
    print("serialized bytes:", (work / f"n{n}.dag").stat().st_size, flush=True)
```
