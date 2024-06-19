use shape_core::Point;

pub struct Wine {
    pub name: String,
    pub country: String,
    pub start: Point<f64>,
    pub end: Point<f64>,
}


pub struct PowerSupply {
    pub name: String,
    pub manufacturer: String,
    pub power: u16,
    pub rating: f32,
}