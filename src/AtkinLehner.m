// src/AtkinLehner.m
//
// Load this file to load the whole library. It loads every module
// below, in the required order.
// The individual modules aren't meant to be loaded on their own.
//
// If you're working with triple covers, load src/triple_covers.m instead:
// it loads this file for you.

load "QuadraticPoints/models_and_maps.m";
load "src/cm_points.m";
load "src/cm_orders.m";
load "src/star_quotients.m";
load "src/modelsX0Nstar.m";
load "src/star_model_cache.m";
load "src/star_degree.m";
load "src/cm_numerics.m";
load "src/classify_covers.m";
load "src/fields_of_definition.m";
load "src/cm_certify.m";
load "src/labeling.m";
load "src/hnf_canonical.m";   // needed by point_search.m (HNF := true)
load "src/point_search.m";
