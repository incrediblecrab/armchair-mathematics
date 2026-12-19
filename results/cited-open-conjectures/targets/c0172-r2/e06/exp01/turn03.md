```python
from pathlib import Path
import subprocess, tempfile

original = Path("/tmp/pent_transfer_xc9fos12/test.cpp").read_text()
audit = r'''
    auto image = [&](U S,int k){
        Tile z{};
        for(U l=S;l;l&=l-1){
            auto &q=T[k][__builtin_ctzll(l)];
            for(int M=0;M<1024;M++)z[M]|=q[M];
        }
        return z;
    };
    U common=bit(ns)-1;
    for(auto t:base)common&=t.s;
    for(;;){
        U next=common; int worst=64;
        for(int k=0;k<(int)shape.size();k++){
            Tile z=image(common,k);
            for(U q:z){worst=min(worst,pc(q&full));for(int r=0;r<5;r++,q=rotateSet(q))next&=q;}
        }
        printf("common-kernel input=%llx states=%d next=%llx min_finished_output=%d\n",
               (unsigned long long)common,pc(common),(unsigned long long)next,worst);
        if(next==common)break;
        common=next;
    }
    int refl[64]={};
    for(int t=0;t<(int)word.size();t++){
        W b=word[t];reverse(b.begin(),b.end());
        for(int m=0;m<nm[t];m++)refl[ids[t][m]]=ids[id.at(canon(b))][m];
    }
    auto reflectSet=[&](U x){U z=0;for(;x;x&=x-1)z|=bit(refl[__builtin_ctzll(x)]);return z;};
    set<U> members,reps;for(auto t:v)members.insert(t.s);
    int finishlo=64,finishhi=0,imagefinishlo=64;long long letters=0;
    for(auto b:base){
        bool yes=false;
        for(U h:members)yes|=(h&b.s)==h;
        if(!yes||!(b.s&full))return 2;
    }
    for(U h:members){
        finishlo=min(finishlo,pc(h&full));finishhi=max(finishhi,pc(h&full));
        U rep=h,s=h;
        for(int r=0;r<5;r++,s=rotateSet(s)){
            if(!members.count(s)||!members.count(reflectSet(s)))return 3;
            rep=min(rep,min(s,reflectSet(s)));
        }
        reps.insert(rep);
        for(int k=0;k<(int)shape.size();k++){
            Tile z=image(h,k);
            for(U q:z){
                if(!(q&full))return 4;
                bool yes=false;for(U l:members)if((l&q)==l){yes=true;break;}
                if(!yes)return 5;
                imagefinishlo=min(imagefinishlo,pc(q&full));letters++;
            }
        }
    }
    printf("final audit: %lld transitions up to relabeling rings, finished states per minimum %d..%d, min finished states in an image %d; dihedral orbits %zu\n",letters,finishlo,finishhi,imagefinishlo,reps.size());
    for(U h:reps)printf("rep %016llx\n",(unsigned long long)h);
    for(int t=0;t<(int)word.size();t++)if(nm[t]>1){
        printf("extra ");for(int c:word[t])printf("%d",c);printf(" ids %d,%d,%d\n",t,ids[t][1],ids[t][2]);
    }
'''
pos = original.rfind("\n}")
assert pos > 0
with tempfile.TemporaryDirectory(prefix="pent_audit_") as d:
    p = Path(d)
    (p/"audit.cpp").write_text(original[:pos]+"\n"+audit+original[pos:])
    subprocess.run(["c++","-std=c++17","-O3",str(p/"audit.cpp"),"-o",str(p/"audit")], check=True)
    subprocess.run([str(p/"audit")], timeout=265, check=True)
```
