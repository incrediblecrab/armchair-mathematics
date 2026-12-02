```python
import base64, itertools as it, pathlib, struct, subprocess, tempfile, time, zlib
import networkx as nx

small="eNpt1E1vwyAMBuB7/5RNnAiyaAJKpO5Gum5abz30/0szkISP5JY8emtsCB3fBo386v1l4icFjrRbpvhiYCZv4fvyyS8ImmDGER94g1UsgVsk3rDPoh0SGhwasU1GotoyCgyB5UwPv40M8FPKApx5bsJ1LAoUoPxFbx2GX2lOzUCPrFeEqM636viR9V6q4CxPJmlqVYKtNE3Gq/pOtNqDhQ6P6kAsWWfeCRfqAnysGmfnSXmyorNVh9CvpL8TPWQlr3aFvd9VVeyXbKm8i6nuo1YKqtsshc40jbXKcLSHrORssWe7EphGKa7GWdfqoQJ/B5T6bVSmCpvavJNWdrLWIWZbDV+l9vsJFWpBqFrHeMa1bhOLqVbFqmVdN01stLjX2p9mw5dqgG9j1iWdJvfblZrqcoX+RHWZDTcg7XrZ73U9+SqrDWdFm40asy9ha12nUKWm76zqLGu1Wtr1UAGeJ+qLfdh1v0Px30Lz7iAsMPIFyxo6Swrvf13JXNk="
snarks="eNp9lM1vG0UYxt+Z8XrX6117vfbuxk78kd04pVJVFQ4oSGnGIWqcCqQ0qdoicTBSRUXFoUL8Wa0Qf0E595wjXCJRIT56gLbcSnienVy4cPk9z8z7zjvvzI59cXH7qy/3F8t7+0/Ci4u7X9+yR3dX+/bAHtoluLD28NiuDhZ2BWs/R87J0uV/a+1iuThAmrUndvHA1hVOjlz0IaL2jj34b/TeN8vPVrcQWdiPWX+1fGKPLfLIB9aulvYI9n9Sj5eXqV/Yy1Qt2migQXhCKAPohuiw4RFNpjSZArR8oN0kgqYYlfaNLzrwfYaAsEnQpR6RAH26NQaGgAn7aSPgmlB00m2jkm6LmoQRXczNgIBo+TE3I2oXAJkhvJjFgFnQYV6Hm3aYTARdzBEhMQy7rlEnTYgZZCYRvd5MXCRjk0QCDODqJgveQ8GTFIwDBYeTohDTDwfaSeAkWmPiVFSvPRMda6DTALocdmMgoeslQNoFMqZUEYGoCYNInCgnPqTVDpUT7cTUwsKUsORtlfw0JW+h5C2UvAWidgHQYzTzSl4ZMCLGDIwzYDoGZozO4EyqcnGCVWYAqVi6YumKpYnaBRVLV/wkFUtXLA1UvQoLs8Lb4lfY4lcAckNwbhQCmxyW/ha+RV6YOQvPmUR4wCgANji34c+ZORcT54V2EkF0kQfbPNcVdnDl0pWz93iaq2zoKhu6xiaAYYsIr9UbNq9zw+t8ATcYv8EmgZjox8CoBZREhSGPo99HL8MP3INx0vzQjXb4UHb4Rnb4fIA1DmdrO3wauXYSOIk+YuIu3oMm6FK6tHbJ7mV0wLkBXUFX1I7RCd2kAKYMTFNgxmFJV/aBiq4a7NYP0zhpOvEpaYaVfOLGSdNJWEvRcOI58Z1cxjqQNGNbkDzY5c3k5ia7v8lOCbppAcwGQAXHjZUT30kEGeBKnER7XEskezzbXr2JceJZzlvOA+UEqDBklXDhfoiHovpEFhExMKQbwsl2+0ikJ0f4YQqdolO3OUfQzdNPRPmNT5EcEfMTkVF6IoqQdbr19BTJ0SnWdk65GzDqA+uAzHv3MecTrfsiQzpChi261kokS4BxdyWKkHFClzwU/LwJ9Ygpjxh4LOLJY1GEeOopAvopjlUjwTCnIyRPnmHz7Jkoh/w7Vvke9bLnIn3vOTbXRAKMIsyNesCYcwR2o0t+EFVmL0Q2zQtRm40zUWvJGS/xDEfoARuaSH7E37T5SdT2+Jz1zlnvnPV+FinClyLdCJh3X6KXwS+YC34V1VC/oUr0Oy628wfdKx7rFa6u+FNUHAHb8V+iuj7RAnr6NYqOXouqkjeoEr0RVXTgSg1Xtd+KTEZvRU2Tv1Gl/Q6dmne89n/QnydKZZ5WqhcDA89T0g48zHXgckDNIiL1MYzGCt1PFG5jCtedKZxyT6G1O0z5F5TB0jM="
def unpack(s):
    return zlib.decompress(base64.b64decode(s))
def targets():
    bases=unpack(small).splitlines()
    data=unpack(snarks)
    graphs,pos=[],0
    while pos<len(data):
        j,=struct.unpack_from("<H",data,pos);pos+=2
        if j==65535:
            end=data.index(b"\n",pos);h=nx.from_graph6_bytes(data[pos:end]);pos=end+1
        else:
            h=graphs[j].copy();t,x,y=data[pos:pos+3];pos+=3;n=len(h)
            if t<3:
                e=sorted(tuple(sorted(e)) for e in h.edges);(a,b),(c,d)=e[x],e[y]
                h.remove_edges_from(((a,b),(c,d)))
                if t==1:c,d=d,c
                h.add_edges_from(((a,c),(b,d)) if t<2 else ((a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)))
            else:
                z,k=data[pos:pos+2];pos+=2;cyc=(x,y,z,n,n+1)
                out=sorted(set.union(*(set(h[v]) for v in cyc[:3]))-set(cyc[:3]))
                q=(out[0],)+next(it.islice(it.permutations(out[1:]),k,None))
                h.remove_edges_from(list(h.edges(cyc[:3])));h.add_nodes_from((n,n+1))
                h.add_edges_from(zip(cyc,cyc[1:]+cyc[:1]));h.add_edges_from(zip(cyc,q))
        graphs.append(h)
        if len(h)>16:
            g=nx.Graph();g.add_nodes_from(range(len(h)));g.add_edges_from(h.edges)
            bases.append(nx.to_graph6_bytes(g,header=False).strip())
    return sorted(bases)

lib=unpack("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").decode()
lib=lib.replace("T low(){","T low(int mode=0,int j=0){")
lib=lib.replace("if((port[m]&zone[m])||(port[15^m]&zone[15^m]))continue;",r'''
            int fixed=mode==1?(1<<j):0;
            int a=m&~fixed,b=(15^m)&~fixed;
            if((port[a]&zone[a])||(port[b]&zone[b]))continue;
            U cban=mode==1?two[p[j]]:mode==2?adj[p[j]]:0;
''')
lib=lib.replace("all&~zone[m],all&~zone[15^m],all,all&~zone[q]", "all&~zone[a],all&~zone[b],all&~cban,all&~zone[q]")
lib=lib.replace("int far=0;",r'''
                    paint[0]|=port[a];paint[1]|=port[b];paint[2]|=port[fixed];
                    U seen=0;
                    for(int col=0;col<4;col++){
                        assert(!(seen&paint[col]));seen|=paint[col];
                        for(U t=paint[col];t;t&=t-1){int v=ix(t);
                            U near=col<2?adj[v]:col==2?two[v]:three[v];
                            assert(!(paint[col]&near&~B(v)));
                        }
                    }
                    assert(seen==all);
                    if(mode==2)assert(!(paint[2]&adj[p[j]]));
                    int far=0;''')
assert "int fixed=" in lib and "all&~cban" in lib and "assert(seen==all)" in lib

main=r'''
struct Frag{
    G h;U all;Ports p;int mult,base,side;
    T extra[2][4]{};int computed=0;
    T get(int k,int j){
        int flag=1<<(4*k+j);
        if(!(computed&flag)){
            S s(h,all,p);T q=s.low(k+1,j);
            extra[k][j]=side?dual(q):q;
            computed|=flag;
        }
        return extra[k][j];
    }
};
struct Group{vector<int> v;W w=0;};
struct Full{
    W near[4][54]{},col[4]{},all=0,ports=0;
    int N;
    static W b(int x){return W(1)<<x;}
    Full(const Frag& l,const Frag& r,const Perm& perm){
        int n=l.h.n;N=n+r.h.n;assert(N<=52);
        all=l.all|(W(r.all)<<n);
        for(int i=0;i<n;i++)near[0][i]=l.h.a[i];
        for(int i=0;i<r.h.n;i++)near[0][n+i]=W(r.h.a[i])<<n;
        for(int j=0;j<4;j++){
            int u=l.p[perm.p[j]],v=n+r.p[j];
            near[0][u]|=b(v);near[0][v]|=b(u);ports|=b(u)|b(v);
        }
        for(int i=0;i<N;i++)near[1][i]=near[0][i];
        for(int k=2;k<4;k++)for(int i=0;i<N;i++){
            W z=near[k-1][i];near[k][i]=z;
            for(;z;z&=z-1)near[k][i]|=near[0][__builtin_ctzll(z)];
        }
        for(W z=all;z;z&=z-1)assert(__builtin_popcountll(near[0][__builtin_ctzll(z)])==3);
    }
    bool search(W rem,W a,W d,W c,W e){
        if(!rem)return true;
        W z=rem&~(a|c|d|e);if(z)return false;
        W a2=a&d,c2=c&e,ax=a|d,cx=c|e;
        z=rem&~(a2|c2|(ax&cx));
        if(!z)z=rem&~((a2&cx)|(c2&ax));
        if(!z)z=rem&~(a2&c2);
        if(!z)z=rem;
        W h=z&-z;int v=__builtin_ctzll(h);rem^=h;
        if((h&a)&&search(rem,a&~near[0][v],d,c,e)){col[0]|=h;return true;}
        if((h&d)&&search(rem,a,d&~near[0][v],c,e)){col[1]|=h;return true;}
        if((h&c)&&search(rem,a,d,c&~near[2][v],e)){col[2]|=h;return true;}
        if((h&e)&&search(rem,a,d,c,e&~near[3][v])){col[3]|=h;return true;}
        return false;
    }
    int check(){
        // All-low and exactly one C have already been excluded. Test
        // exactly one D, then no D on the interface, then unrestricted.
        for(int t=0;t<3;t++){
            bool sat=false;
            if(t==0){
                for(W z=ports;z&&!sat;z&=z-1){
                    W h=z&-z;
                    sat=search(all,all,all,all&~ports,(all&~ports)|h);
                }
            }else sat=search(all,all,all,all,t==1?all&~ports:all);
            if(!sat)continue;
            W seen=0;for(int j=0;j<4;j++){
                assert(!(seen&col[j]));seen|=col[j];
                for(W z=col[j];z;z&=z-1){int i=__builtin_ctzll(z);assert(!(col[j]&near[j][i]&~b(i)));}
            }assert(seen==all);return t;
        }return 3;
    }
    string g6(){
        vector<int> v;for(W z=all;z;z&=z-1)v.push_back(__builtin_ctzll(z));
        string out(1,char(63+v.size()));int x=0,k=0;
        for(size_t j=1;j<v.size();j++)for(size_t i=0;i<j;i++){
            x=x*2+!!(near[0][v[i]]&b(v[j]));if(++k==6){out+=char(63+x);x=k=0;}}
        if(k)out+=char(63+(x<<(6-k)));return out;
    }
};
int main(){
    vector<string> bases;vector<Frag> f[2];map<T,Group> gr[2];vector<Perm> perms;
    Ports pi{0,1,2,3};do{perms.emplace_back(pi);}while(next_permutation(pi.begin(),pi.end()));
    string s;
    while(getline(cin,s)){if(s.empty())continue;int base=bases.size();bases.push_back(s);G g(s);Orb o(g);
        o.visit([&](int side,int mult,const G& h,U all,Ports p){
            T t=S(h,all,p).low();if(side)t=dual(t);
            auto& g=gr[side][t];g.v.push_back(f[side].size());g.w+=mult;
            f[side].push_back({h,all,p,mult,base,side});});
    }
    W counts[7]{},weights[7]{},small[7]{},fallback=0;
    cout<<"Catalogue "<<bases.size()<<" orbit representatives "<<f[0].size()<<" "<<f[1].size()
        <<" initial queries "<<queries<<endl;
    for(auto& [x,g]:gr[0])for(const auto& perm:perms){
        T px=perm.move(x);
        vector<Group*> failures;
        for(auto& [y,h]:gr[1]){
            if(!hits(px,y)){failures.push_back(&h);continue;}
            counts[0]+=W(g.v.size())*h.v.size();weights[0]+=g.w*h.w;
        }
        if(failures.empty())continue;
        for(int li:g.v){
            Frag& l=f[0][li];T moved[2][4]{};bool ready[2][4]{};
            for(auto* h:failures)for(int ri:h->v){
                Frag& r=f[1][ri];int stage=0;
                for(int k=0;k<2&&!stage;k++)for(int j=0;j<4;j++){
                    if(!ready[k][j]){
                        moved[k][j]=perm.move(l.get(k,perm.p[j]));ready[k][j]=true;
                    }
                    if(hits(moved[k][j],r.get(1-k,j))){stage=1+k;break;}
                }
                if(!stage){
                    ++fallback;Full test(l,r,perm);stage=3+test.check();
                    if(stage==6&&counts[6]<5){
                        cout<<"UNSAT candidate "<<test.g6()<<" bases "<<bases[l.base]<<" "<<bases[r.base]
                            <<" left ports";for(int u:l.p)cout<<" "<<u;
                        cout<<" right ports";for(int u:r.p)cout<<" "<<u;
                        cout<<" permutation";for(int j:perm.p)cout<<" "<<j;cout<<endl;
                    }
                }
                counts[stage]++;weights[stage]+=W(l.mult)*r.mult;
                if(l.h.n<=16&&r.h.n<=16)small[stage]++;
            }
        }
    }
    for(int k=0;k<7;k++)cout<<"stage "<<k<<" orbit-matching "<<counts[k]<<" weighted "<<weights[k]
        <<" small-fallback "<<small[k]<<endl;
    assert(accumulate(counts,counts+7,W(0))==45969422160ULL);
    assert(accumulate(weights,weights+7,W(0))==81253986192ULL);
    assert(accumulate(small+1,small+7,W(0))==59690);
    cout<<"Direct full-distance fallback cases "<<fallback<<" constrained fragment searches "<<queries<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    w=pathlib.Path(name)
    (w/"g.cpp").write_text(lib+main)
    subprocess.run(["g++","-std=c++17","-O3","g.cpp","-o","g"],cwd=w,check=True)
    t=time.monotonic()
    subprocess.run(["./g"],cwd=w,input=b"\n".join(targets())+b"\n",check=True,timeout=265)
    print("Elapsed seconds",round(time.monotonic()-t,2),flush=True)
```
