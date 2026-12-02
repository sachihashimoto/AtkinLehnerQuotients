// tests/test_cm_class_numbers.m
//
// data/cm_class_numbers.m (written by scripts/cm_small_class_numbers.m) against
// lists computed independently:
//   - every order of class number 1, 2 and 4, from CMClassLists() and
//     CMClassListsDeg2() in src/cm_orders.m;
//   - the number of fundamental discriminants of class number 1..10 (Watkins,
//     Math. Comp. 73 (2004), Table 4);
//   - every listed |D| has the stated class number (counted afresh from reduced
//     primitive forms, sampled).
//
// Runtime: a few seconds.

load "src/AtkinLehner.m";
load "data/cm_class_numbers.m";
load "tests/assertions.m";
SetSeed(1);

results := NewResults();

AssertEqual(~results, Set(CM_DISCS_BY_H[1]), CMClassLists()[1], "class number 1: all orders");
AssertEqual(~results, Set(CM_DISCS_BY_H[2]), CMClassLists()[2], "class number 2: all orders");
AssertEqual(~results, Set(CM_DISCS_BY_H[4]), CMClassListsDeg2()[4], "class number 4: all orders");

WATKINS_COUNTS := [9, 18, 16, 54, 25, 51, 31, 131, 34, 87];
for h in [1..10] do
    nfund := #[a : a in CM_DISCS_BY_H[h] | IsFundamentalDiscriminant(-a)];
    AssertEqual(~results, nfund, WATKINS_COUNTS[h],
        Sprintf("class number %o: number of fundamental discriminants", h));
end for;

function PrimitiveClassNumber(D)
    return #[f : f in ReducedForms(BinaryQuadraticForms(D)) | GCD(Eltseq(f)) eq 1];
end function;

for h in Sort(Setseq(Keys(CM_DISCS_BY_H))) do
    sample := #CM_DISCS_BY_H[h] le 3 select CM_DISCS_BY_H[h]
              else [CM_DISCS_BY_H[h][i] : i in [1, #CM_DISCS_BY_H[h] div 2, #CM_DISCS_BY_H[h]]];
    for a in sample do
        AssertEqual(~results, PrimitiveClassNumber(-a), h, Sprintf("h(%o) = %o", -a, h));
    end for;
end for;

Report(~results, "test_cm_class_numbers");
