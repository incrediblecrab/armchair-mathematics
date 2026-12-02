```python
from pathlib import Path
import tempfile, subprocess, shutil

work = Path(tempfile.mkdtemp(prefix="dd-minrank-"))
print("Replay directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
U mask(int k){return (U(1)<<k)-1;}
U gray(U r){return r^(r>>1);}
U rankof(U x){for(int s=1;s<64;s*=2)x^=x>>s;return x;}
U rot(U x,int n,int j){return ((x<<j)&mask(n))|(x>>(n-j));}
U rep(U a,int k,int len){
    if(len<=k)return a>>(k-len);
    int s=k;
    while(2*s<=len){a=(a<<s)|a;s*=2;}
    return (a<<(len-s))|(a>>(2*s-len));
}
int n,H,K,M;
struct Node{I a,b;};
struct DAG{
    vector<Node> v={{0,0},{0,0}};
    unordered_map<U,I> tab;
    I join(I a,I b){
        if(!a&&!b)return 0;
        U key=(U(a)<<32)|b;
        auto p=tab.emplace(key,(I)v.size());
        if(p.second)v.push_back({a,b});
        return p.first->second;
    }
    // Intersect a depth-k language with the inclusive integer interval.
    I slice(I id,int k,U lo,U hi){
        if(!id||lo>hi||lo>mask(k))return 0;
        if(!lo&&hi>=mask(k))return id;
        assert(k);
        U s=U(1)<<(k-1);
        Node c=v[id];
        I a=lo<s?slice(c.a,k-1,lo,min(hi,s-1)):0;
        I b=hi>=s?slice(c.b,k-1,lo>=s?lo-s:0,hi-s):0;
        return join(a,b);
    }
    I unite(I a,I b){
        if(!a||a==b)return b;
        if(!b)return a;
        Node x=v[a],y=v[b];
        I l=unite(x.a,y.a),r=unite(x.b,y.b);
        return join(l,r);
    }
    I lowerhalf(U h,U lo,U hi){
        U q[64]={},cut[64]={};
        vector<U> spl={lo,hi+1};
        for(int l=1;l<M;l++){
            int j=n-l;
            q[l]=h>>(H-l);
            U B=gray(q[l]),A=rep(B,l,j),w=(A<<l)|B;
            // In the equality case B is the actual final l-bit word.
            // Compare A with prefix_j(B^infty); evaluate a tie literally.
            bool eqok=rankof(w)<=rankof((B<<j)|A);
            cut[l]=(rankof(A)+eqok)<<l;
            if(lo<cut[l]&&cut[l]<=hi)spl.push_back(cut[l]);
        }
        sort(spl.begin(),spl.end());
        spl.erase(unique(spl.begin(),spl.end()),spl.end());
        I out=0;
        for(size_t t=1;t<spl.size();t++){
            I a=1,b=1;
            for(int l=1;l<M;l++){
                I s=join(a,b);
                U extra=spl[t-1]>=cut[l];
                a=slice(s,l,q[l]+extra,mask(l));
                U top=mask(l)-q[l];
                b=top<extra?0:slice(s,l,0,top-extra);
            }
            I p=slice(join(a,b),M,spl[t-1]&mask(M),(spl[t]-1)&mask(M));
            out=unite(out,p);
        }
        return out;
    }
    bool bound(int j,U r,U &lo,U &hi){
        int l=n-j;
        U A=gray(r),B=rep(A,j,l),w=(A<<l)|B,vv=rankof(w);
        bool strict=vv>rankof((B<<j)|A);
        lo=max(lo,r<<l);hi=min(hi,((r+1)<<l)-1);
        if(r&1){if(vv<strict)return false;hi=min(hi,vv-strict);}
        else lo=max(lo,vv+strict);
        return lo<=hi;
    }
    I upper(int j,U r,U lo,U hi){
        if(!bound(j,r,lo,hi))return 0;
        if(j==H)return lowerhalf(r,lo,hi);
        I a=upper(j+1,r*2,lo,hi),b=upper(j+1,r*2+1,lo,hi);
        return join(a,b);
    }
    I shard(U pre){
        U lo=1,hi=mask(n-1);
        for(int j=1;j<K;j++)
            if(!bound(j,pre>>(K-j),lo,hi))return 0;
        return upper(K,pre,lo,hi);
    }
    I pack(I id,vector<I>&rem,vector<Node>&out){
        if(id<=1)return id;
        if(rem[id])return rem[id];
        Node c=v[id];
        I a=pack(c.a,rem,out),b=pack(c.b,rem,out);
        rem[id]=out.size();out.push_back({a,b});return rem[id];
    }
};
void put(ostream& f,I x){f.write((const char*)&x,4);}
I get(istream& f){I x;f.read((char*)&x,4);assert(f);return x;}
U expected(){
    U sum=0;
    for(int j=0;j<n;j++){
        int a=n,b=j;
        while(b){int t=a%b;a=b;b=t;}
        sum+=U(1)<<a;
    }
    return sum/n-2;
}
struct Info{U cnt=0,lo=0,hi=0;int depth=0;bool bad=false;};
U fail=0,graphfail=0,nonex=0;map<pair<int,int>,U> groups;
ofstream failures;
bool bad(U a,U b){U d=a^b;assert(a<b);return (d&(d+1))!=0;}
void examine(U a,U b){
    if(!bad(a,b))return;
    U x=gray(a),y=gray(b);
    int per=1;while(rot(x,n,per)!=x)per++;
    int wt=__builtin_popcountll(x>>(n-per));
    int hd=__builtin_popcountll(x^y),rd=hd;
    for(int j=1;j<n;j++)rd=min(rd,__builtin_popcountll(x^rot(y,n,j)));
    failures<<a<<' '<<b<<' '<<per<<' '<<wt<<' '<<hd<<' '<<rd<<'\n';
    groups[{per,wt}]++;fail++;graphfail+=rd>1;nonex+=per==n||!(wt&1);
}
void listbad(I id,U p,const vector<Node>&v,const vector<Info>&s){
    if(!s[id].bad)return;
    Node c=v[id];U a=p*2,b=a+1;
    listbad(c.a,a,v,s);
    int k=s[id].depth-1;
    if(c.a&&c.b)examine((a<<k)|s[c.a].hi,(b<<k)|s[c.b].lo);
    listbad(c.b,b,v,s);
}
void verify(const char*path){
    ifstream f(path,ios::binary);assert(get(f)==0x44444731);
    n=get(f);K=get(f);U total=0,nodes=0,last=0,first=0;
    fail=graphfail=nonex=0;groups.clear();
    failures.open(string(path)+".bad.tsv");
    for(I pre=0;pre<(I(1)<<(K-1));pre++){
        I sz=get(f),root=get(f);assert(sz>=2&&root<sz);
        vector<Node> v(sz);vector<Info>s(sz);
        s[1].cnt=1;
        for(I i=2;i<sz;i++){
            I a=get(f),b=get(f); assert((a||b)&&a<i&&b<i);
            v[i]={a,b};auto &z=s[i],&x=s[a],&y=s[b];
            int k=a?x.depth:y.depth;assert(!a||!b||x.depth==y.depth);
            U u=U(1)<<k;
            z.depth=k+1;z.cnt=x.cnt+y.cnt;
            z.lo=a?x.lo:u+y.lo;z.hi=b?u+y.hi:x.hi;
            z.bad=x.bad||y.bad||(a&&b&&bad(x.hi,u+y.lo));
        }
        if(root){
            auto z=s[root];assert(z.depth==n-K);
            U p=U(pre)<<(n-K),low=p|z.lo;
            if(!total)first=low;
            examine(last,low);listbad(root,pre,v,s);
            last=p|z.hi;total+=z.cnt;
        }
        nodes+=sz-2;
    }
    assert(f.peek()==EOF);
    U end=rankof(mask(n));
    examine(last,end);failures.close();
    cout<<"n "<<n<<" shard_nodes "<<nodes<<" count "<<total<<" Burnside "<<expected()
        <<" first "<<first<<" last "<<last<<" constant_end "<<end
        <<" endpoint_HD "<<__builtin_popcountll(gray(first))<<" "
        <<__builtin_popcountll(gray(last)^mask(n))<<"\n";
    cout<<"bad_including_endpoints "<<fail<<" rotational_HD_gt_1_among_bad "<<graphfail
        <<" nonexempt_bad "<<nonex<<"\n";
    for(auto g:groups)cout<<"period "<<g.first.first<<" root_weight "<<g.first.second<<" count "<<g.second<<"\n";
    assert(total==expected());
}
int main(int argc,char**argv){
    assert(argc==4);
    if(string(argv[1])=="read"){verify(argv[3]);return 0;}
    n=atoi(argv[2]);H=(n+1)/2;M=n-H;K=min(H,11);
    ofstream f(argv[3],ios::binary);assert(f);
    put(f,0x44444731);put(f,n);put(f,K);
    for(I p=0;p<(I(1)<<(K-1));p++){
        DAG d;I r=d.shard(p);
        vector<I> rem(d.v.size());vector<Node> out(2);
        I root=d.pack(r,rem,out);
        put(f,out.size());put(f,root);
        for(I i=2;i<out.size();i++){put(f,out[i].a);put(f,out[i].b);}
    }
    f.close();assert(f);
    verify(argv[3]);
}
'''
(work/"dd.cpp").write_text(src)
cmd = [shutil.which("c++") or "g++", "-O3", "-std=c++17", "dd.cpp", "-o", "dd"]
subprocess.run(cmd, cwd=work, check=True)
for n in (8, 17, 38, 43):
    p = work/f"n{n}.dag"
    subprocess.run([str(work/"dd"), "build", str(n), str(p)], check=True)
    if n < 20:
        def rk(x):
            v=0
            while x:
                v^=x
                x>>=1
            return v
        def rot(x,j):
            return ((x<<j)&((1<<n)-1))|(x>>(n-j))
        exact=[a for a in range(1<<n) if all(a<=rk(rot(a^(a>>1),j)) for j in range(1,n))]
        bad=[(a,b) for a,b in zip(exact,exact[1:]) if (a^b)&((a^b)+1)]
        got=[tuple(map(int,s.split()[:2])) for s in Path(str(p)+".bad.tsv").read_text().splitlines()]
        assert got==bad
        print("direct control", n, len(exact)-2, len(bad), flush=True)
    else:
        print("artifact", p.name, p.stat().st_size, "bytes; first three failure rows:",
              Path(str(p)+".bad.tsv").read_text().splitlines()[:3], flush=True)
```
